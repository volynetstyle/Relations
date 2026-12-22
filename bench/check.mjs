// Reproduce the frozen baseline from a checkout. No package installation.
import assert from 'node:assert/strict'
import {execFileSync, spawnSync} from 'node:child_process'
import {readFileSync} from 'node:fs'
import {join} from 'node:path'
import {fileURLToPath} from 'node:url'

const args = process.argv.slice(2)
const full = args.length === 1 && args[0] === '--full'
if (args.length && !full) {
  console.error('Usage: node bench/check.mjs [--full]')
  process.exit(1)
}

const cwd = fileURLToPath(new URL('../', import.meta.url))
const bin = name => join(cwd, '.lake/build/bin', name + (process.platform === 'win32' ? '.exe' : ''))
const example = name => JSON.parse(readFileSync(join(cwd, 'examples', name + '.json'), 'utf8'))
const run = (cmd, ...args) => execFileSync(cmd, args, {cwd, stdio:'inherit'})

run('lake', 'build')
run('lake', 'env', 'lean', 'bench/Audit.lean')

const demo = (...args) => execFileSync(bin('relations'), args, {cwd, encoding:'utf8'})
const rows = demo().split(/\r?\n/).filter(line => line.split(' | ').length === 8)
assert.equal(rows.length, 23) // header and 22 cases
assert.match(demo('--research'), /n=2  .*\(3,3,0\)/)

function request(name, flags, input, reject = false) {
  const r = spawnSync(bin(name), flags, {cwd, input, encoding:'utf8'})
  if (r.error) throw r.error
  if (reject) {
    assert.equal(r.status, 1, name + ' should reject ' + input)
    assert.equal(r.stdout, '')
    assert(r.stderr.trim())
    return
  }
  assert.equal(r.status, 0, r.stderr)
  assert.equal(r.stderr, '')
  return JSON.parse(r.stdout)
}

// Each batch is atomic, including validation of the last row.
for (const [name, flags, fixture, mixed] of [
  ['gate', [], 'order', {observed:[]}],
  ['gate', ['--review'], 'review', {strategy:[]}],
  ['synth', [], 'hyperedge', {challengers:[]}],
  ['synth', [], 'greedy-trap', {horizon:1}],
]) {
  const row = example(fixture)
  const send = (input, reject) => request(name, flags, JSON.stringify(input), reject)
  const single = send(row)
  assert.deepEqual(send([row]), [single])
  send([row, {...row, ...mixed}], true)
  send({...row, probes:row.probes.map(p => ({...p, cost:[0,-1,0]}))}, true)
  request(name, flags, '{', true)
  if (fixture === 'review') {
    assert.equal(single.status, 'observe')
    assert.equal(single.checked, 4)
    assert.deepEqual(single.budget, [2,2,0])
    assert.deepEqual(single.counterexamples.map(x => x.witness), ['wrong-default','wrong-key'])
  }
}
for (const name of ['relations','gate','synth'])
  request(name, ['--unknown'], '{}', true)
console.log('OK: demos, single and batch JSON, mixed protocols, invalid inputs')

run(process.execPath, 'bench/basis.mjs')
run(process.execPath, 'bench/gate.mjs')
run(process.execPath, 'bench/pilot/replay.mjs', ...(full ? [] : ['--model-only']))
if (full) run(process.execPath, 'bench/synth-ms.mjs')
console.log(full ? 'OK: full replay with local packages' : 'OK: model checks (local package execution excluded)')
