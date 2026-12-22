// A bounded language of parser variants and experiments on the pilot's ms package.
// Only the trusted local release and the fixed edits below are executed.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {spawnSync} from 'node:child_process'
import {fileURLToPath} from 'node:url'
import {original, apply, load} from './pilot/programs.mjs'
import {tasks} from './pilot/tasks.mjs'
import {extra} from './pilot/record/probes.mjs'

const task = tasks.find(t => t.id === 'ms')
const edits = JSON.parse(readFileSync(new URL('pilot/record/edits.json', import.meta.url)))
const release = original(task)
const corrected = apply(release, edits.ordinary.ms)
const mutations = [
  ['leading-dot', src => src.replace('(-?', '(-?(?!\\.)')],
  ['zero', src => src.replace('var n = parseFloat(match[1]);', '$& if (n === 0) return;')],
  ['uppercase', src => src.replace('var n = parseFloat(match[1]);', "$& if (match[2] === 'WK') return;")],
]
const programs = []
for (let mask = 0; mask < 2 ** mutations.length; mask++) {
  let src = corrected
  const traits = []
  for (const [i, [name, edit]] of mutations.entries()) {
    if (!(mask & (1 << i))) continue
    const next = edit(src)
    assert.notEqual(next, src, 'Mutation did not apply')
    traits.push(name)
    src = next
  }
  programs.push({name: traits.join('+') || 'corrected', run: load(src)})
}
programs.push({name:'release', run:load(release)})

// Exact binary fractions. This oracle knows week duration, not parser internals.
const inputs = []
for (const sign of ['', '-'])
  for (const number of ['0', '1', '2', '.5', '.25', '0.5', '1.5'])
    for (const space of ['', ' '])
      for (const alias of ['wk', 'wks', 'Wk', 'WK', 'WKS']) {
        const name = sign + number + space + alias
        const expected = Number(sign + number) * 7 * 24 * 60 * 60 * 1000
        inputs.push({name, expected, cost:[name.length,1,0],
          column: programs.map(p => p.run(name) === expected)})
      }

const observed = ['1.5 Wk','2wk','-0.5 WKS']
const byName = name => inputs.find(q => q.name === name)
for (const [i,p] of programs.entries()) {
  assert.deepEqual(observed.map(name => byName(name).column[i]),
    [extra.ms,task.a,task.b].map(probe => probe(p.run)))
}

// Two identical columns have identical decision power. Keep one shortest
// representative per new column, retaining tied spellings for the report.
const reps = new Map()
const key = q => q.column.map(Number).join('')
const known = new Set(observed.map(name => key(byName(name))))
for (const q of inputs) {
  if (known.has(key(q))) continue
  const old = reps.get(key(q))
  if (!old || q.name.length < old.name.length) reps.set(key(q), q)
}
const probes = [...observed.map(byName), ...reps.values()]
const request = {
  actions:['keep','patch'],
  observed,
  probes:probes.map(({name,cost}) => ({name,cost})),
  worlds:programs.map(({name},i) => ({
    name,
    allowed:[inputs.every(q => q.column[i]) ? 'keep' : 'patch'],
    answers:probes.map(q => q.column[i]),
  })),
  strategy:[{on:[true,true,true],action:'keep'},{on:[false,false,false],action:'patch'}],
}
if (process.argv.includes('--request')) {
  console.log(JSON.stringify(request,null,2))
  process.exit(0)
}
assert.deepEqual(request,JSON.parse(readFileSync(new URL('../examples/ms-basis.json',import.meta.url))))
const exe = fileURLToPath(new URL('../.lake/build/bin/synth'+(process.platform==='win32'?'.exe':''), import.meta.url))
const resp = spawnSync(exe, [], {input:JSON.stringify(request),encoding:'utf8'})
if (resp.error) throw resp.error
assert.equal(resp.status,0,resp.stderr)
const report = JSON.parse(resp.stdout)
const conflict = report.counterexample
assert.deepEqual(conflict.worlds.map(s => s.name), ['corrected','leading-dot'])
assert.equal(report.strategyViolations.length,7)
const witness = byName(conflict.witnesses[0].probe)
// Check minimality against the full grammar before column compression.
const separates = q => q.column[0] !== q.column[1]
assert.equal(programs.length,9)
assert.equal(inputs.length,140)
assert.equal(new Set(inputs.map(q => q.name)).size,140)
assert(separates(witness))
assert(separates(byName('.25wks')))
assert.equal(witness.name.length, Math.min(...inputs.filter(separates).map(q => q.name.length)))
assert.equal(witness.name, '.5wk')
const shortest = inputs.filter(q => separates(q) && q.name.length === witness.name.length).map(q => q.name)
assert.deepEqual(shortest,['.5wk','.5Wk','.5WK'])
// Independent uncompressed oracle. At least two probes are necessary. Three
// cost at least nine bytes, so a seven-byte pair dominates every larger set.
function sufficient(suite) {
  return programs.every((_,i) => programs.every((_,j) =>
    request.worlds[i].allowed[0] === request.worlds[j].allowed[0] ||
    suite.some(q => q.column[i] !== q.column[j])))
}
const current = observed.map(byName)
const bytes = ([a,b]) => a.name.length + b.name.length
const canonical = pair => pair.map(key).sort().join('/')
function checkFrontier(base,frontier) {
  const pool = inputs.filter(q => !base.includes(q))
  assert(pool.every(q => q.name.length >= 3 && !sufficient([...base,q])))
  const pairs = []
  for (const [i,a] of pool.entries()) {
    for (const b of pool.slice(i+1)) {
      if (sufficient([...base,a,b])) pairs.push([a,b])
    }
  }
  const min = Math.min(...pairs.map(bytes))
  assert.equal(min,7)
  const cheapest = pairs.filter(p => bytes(p) === min)
  assert.equal(cheapest.length,5)
  assert.deepEqual([...new Set(cheapest.map(canonical))].sort(),
    frontier.map(x => canonical(x.probes.map(byName))).sort())
  for (const {policy,probes:added,cost} of frontier) {
    assert.deepEqual(cost,[7,2,0])
    assert(cheapest.some(pair => pair.every(q => added.includes(q.name))))
    for (const [i,s] of request.worlds.entries()) {
      const signature = [...base, ...added.map(byName)].map(q => q.column[i])
      const cell = policy.find(c => c.on.join() === signature.join())
      assert(cell.support.includes(s.name) && s.allowed.includes(cell.action))
    }
  }
  return cheapest.map(pair => pair.map(q => q.name))
}
const cheapest = checkFrontier([],report.bases)
assert.deepEqual(checkFrontier(current,report.extensions),cheapest)
console.log('Programs:', programs.length, 'inputs:', inputs.length, 'new distinct columns:', reps.size)
console.log('Violations of old policy:',report.strategyViolations.length)
console.log('First conflict:', conflict.worlds.map(w=>w.name).join(' vs '), 'at',conflict.worlds[0].on)
console.log('Shortest witnesses:',shortest)
for (const q of [byName('.25wks'),witness])
  console.log(q.name,'=>',programs[0].run(q.name),'vs',programs[1].run(q.name))
console.log('Pareto-minimal extensions (one spelling per column):')
for(const x of report.extensions) console.log(x.probes,x.cost)
console.log('All shortest concrete pairs (bases and extensions):',cheapest)
