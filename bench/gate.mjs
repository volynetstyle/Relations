// Run from the repository root after lake build. No network, file edits or user prompts.
import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { spawnSync } from 'node:child_process'
import { fileURLToPath } from 'node:url'

const example = JSON.parse(readFileSync(new URL('../examples/order.json', import.meta.url)))
const exe = fileURLToPath(new URL('../.lake/build/bin/gate' + (process.platform === 'win32' ? '.exe' : ''), import.meta.url))
function solve(input, invalid = false) {
  const result = spawnSync(exe, [], { input: JSON.stringify(input), encoding: 'utf8' })
  if (result.error) throw result.error
  if (invalid) {
    assert.equal(result.status, 1)
    assert.ok(result.stderr.trim())
    return
  }
  assert.equal(result.status, 0, result.stderr)
  return JSON.parse(result.stdout)
}

const subset = (...indexes) => ({ ...example, worlds: indexes.map(i => example.worlds[i]) })
const problems = [
  subset(2, 3),          // common action even though the contract is unknown
  subset(0, 2),          // unit contract is known
  subset(1, 3),          // order contract is known
  subset(0, 1),          // identical code, only the contract distinguishes the worlds
  subset(0, 1, 2, 3),    // adaptively inspect, then ask only if necessary
]
const [ready, unit, order, ask, all, shallow, denied, impossible, noAction] = solve([
  ...problems,
  { ...example, horizon: 1 },
  { ...problems[3], worlds: problems[3].worlds.map((s, i) =>
    i ? s : { ...s, answers: [false, false, null] }) },
  { ...example, probes: [], worlds: example.worlds.map(s => ({ ...s, answers: [] })) },
  { ...example, worlds: [{ ...example.worlds[0], allowed: [] }] },
])
assert.equal(ready.status, 'commit')
assert.deepEqual(ready.frontier.map(x => x.budget), [[0, 0, 0]])
assert.equal(ask.frontier[0].plan.probe, 'ask')
for (const r of [shallow, denied, impossible, noAction])
  assert.deepEqual(r, { status: 'blocked', frontier: [] })
assert.deepEqual(new Set(all.frontier.map(x => x.budget.join(','))), new Set(['92,102,1','32,118,1']))
solve({ ...example, worlds: [] }, true)
solve({ ...example, worlds: [{ ...example.worlds[0], answers: [] }] }, true)

// All source strings below are generated here, never supplied by a user or by the planner.
const base = 'const each = price; const sum = each * count; return sum;'
function patch(src, action) {
  switch (action) {
    case 'unit': return src.replace('const each = ', 'const each = fee + ')
    case 'order': return src.replace('return ', 'return fee + ')
    case 'keep': return src
    default: throw new Error('Invalid action')
  }
}
function fixture(name, i) {
  const perUnit = name.endsWith('Unit')
  const fee = 1 + (i * 37) % 101
  const price = 101 + i * 17
  const existing = name.startsWith('already')
  const body = patch(base, existing ? (perUnit ? 'unit' : 'order') : 'keep')
  const source = 'const fee = ' + fee + '; ' + body
  const compile = src => new Function('price', 'count', src)
  return {
    // The discriminator uses a single item. Both contracts agree at count 1.
    probe: {
      inspect: () => source.includes('fee +'),
      test: () => compile(source)(price, 1) === price + fee,
      ask: () => perUnit,
    },
    // Holdout tests are unavailable to the three policies. Discard failed trial edits.
    evaluate(action) {
      const candidate = patch(source, action)
      const run = compile(candidate)
      const ok = [2, 3, 9, 17].every(n =>
        run(price, n) === price * n + fee * (perUnit ? n : 1))
      return { ok, rollback: !ok && candidate !== source }
    },
  }
}

const intersection = (problem, belief) =>
  problem.actions.filter(a => belief.length && belief.every(s => s.allowed.includes(a)))

// Recheck all returned decision trees independently, including both branches,
// each leaf's certificate and the maximum price along actual paths.
function verify(problem, item) {
  const max = [0, 0, 0]
  function walk(plan, belief, cost, depth) {
    if (!belief.length) return assert.equal(plan.blocked, true)
    if (plan.commit) {
      assert.deepEqual(plan.support, belief.map(s => s.name))
      assert.ok(intersection(problem, belief).includes(plan.commit))
      cost.forEach((x, i) => { max[i] = Math.max(x, max[i]) })
      return
    }
    assert.ok(depth < problem.horizon)
    assert.deepEqual(intersection(problem, belief), [])
    const idx = problem.probes.findIndex(q => q.name === plan.probe)
    assert.ok(idx >= 0 && belief.every(s => typeof s.answers[idx] === 'boolean'))
    const next = cost.map((x, i) => x + problem.probes[idx].cost[i])
    for (const o of [true, false])
      walk(plan[o], belief.filter(s => s.answers[idx] === o), next, depth + 1)
  }
  walk(item.plan, problem.worlds, [0,0,0], 0)
  assert.deepEqual(max, item.budget)
}
const solutions = [ready, unit, order, ask, all]
solutions.forEach((s, i) => s.frontier.forEach(item => verify(problems[i], item)))

function run(strategy) {
  const score = { success: 0, failures: 0, wrongEdits: 0, probes: 0,
    tokenBudget: 0, simulatedMs: 0, questions: 0, rollbacks: 0 }
  for (let i = 0; i < 100; i++) {
    const kind = i % problems.length
    const problem = problems[kind]
    const hidden = problem.worlds[Math.floor(i / problems.length) % problem.worlds.length]
    const task = fixture(hidden.name, i)
    let belief = problem.worlds
    function observe(name) {
      const idx = problem.probes.findIndex(q => q.name === name)
      const [tokens, ms, questions] = problem.probes[idx].cost
      score.probes++
      score.tokenBudget += tokens
      score.simulatedMs += ms
      score.questions += questions
      const answer = task.probe[name]()
      belief = belief.filter(s => s.answers[idx] === answer)
      assert.ok(belief.length, 'Unexpected observation, abort commit')
      return answer
    }
    let action
    if (strategy === 'baseline') {
      // No probes. Use the common action if available, else the first hypothesis.
      action = intersection(problem, belief)[0] ?? belief[0].allowed[0]
    } else if (strategy === 'always') {
      for (const q of problem.probes) observe(q.name)
      action = intersection(problem, belief)[0]
    } else {
      // Distinct tie-breaks on the SAME certified frontier. Never rank unsafe edits.
      const options = solutions[kind].frontier
      const pick = strategy === 'gatedTest' ? options.find(x => x.plan.probe === 'test') : null
      let plan = (pick ?? options[0]).plan
      while (plan.probe) plan = plan[observe(plan.probe)]
      assert.ok(!plan.blocked && intersection(problem, belief).includes(plan.commit))
      action = plan.commit
    }
    const { ok, rollback } = task.evaluate(action)
    score.success += Number(ok)
    score.failures += Number(!ok)
    score.wrongEdits += Number(!ok && action !== 'keep')
    score.rollbacks += Number(rollback)
  }
  return score
}
const scores = Object.fromEntries(['baseline','always','gated','gatedTest'].map(s => [s,run(s)]))
assert.equal(scores.gated.success, 100)
assert.equal(scores.gatedTest.success, 100)
assert.ok(scores.gatedTest.tokenBudget < scores.gated.tokenBudget)
assert.ok(scores.gatedTest.simulatedMs > scores.gated.simulatedMs)
assert.equal(scores.always.success, 100)
assert.equal(scores.baseline.success, 55)
assert.deepEqual([scores.always.probes, scores.always.questions], [300, 100])
for (const s of [scores.gated, scores.gatedTest])
  assert.deepEqual([s.probes, s.questions], [90, 30])
console.table(scores)
