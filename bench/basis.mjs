// Independent small-instance oracle for the standalone Lean executable.
import {spawnSync} from 'node:child_process'
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {fileURLToPath} from 'node:url'

const exe = fileURLToPath(new URL('../.lake/build/bin/synth' +
  (process.platform === 'win32' ? '.exe' : ''), import.meta.url))
function solve(input, reject = false) {
  const r = spawnSync(exe, [], {input:JSON.stringify(input), encoding:'utf8', maxBuffer:16*1024*1024})
  if (r.error) throw r.error
  if (reject) return assert.equal(r.status,1,r.stderr)
  assert.equal(r.status,0,r.stderr)
  return JSON.parse(r.stdout)
}

const dominates = (a,b) => a.every((v,i) => v <= b[i]) && a.some((v,i) => v < b[i])
const subset = (a,b) => a.every(x => b.includes(x))
function check(req, result) {
  const {worlds,actions,probes,observed} = req
  const names = probes.map(q => q.name)
  const signature = (w,qs) => qs.map(q => w.answers[names.indexOf(q)])
  const cost = qs => [0,1,2].map(i => qs.reduce((n,q) => n+probes[names.indexOf(q)].cost[i],0))
  const common = rows => actions.filter(a => rows.every(w => w.allowed.includes(a)))
  const uniform = (rows,qs) => rows.every(w => signature(w,qs).join()===signature(rows[0],qs).join())
  const partition = qs => {
    const groups = new Map()
    for (const w of worlds) {
      const id = signature(w,qs).join()
      if (!groups.has(id)) groups.set(id,[])
      groups.get(id).push(w)
    }
    return [...groups.values()]
  }
  const complete = qs => partition(qs).every(rows => common(rows).length > 0)
  const status = complete(observed) ? 'complete' : complete(names) ? 'refine' : 'blocked'
  assert.equal(result.status,status)
  assert.deepEqual(result.observed,observed)
  if (req.strategy) {
    const invalid = worlds.flatMap(w => {
      const on = signature(w,observed)
      const action = req.strategy.find(r => r.on.join() === on.join())?.action ?? null
      return w.allowed.includes(action) ? [] : [{world:w.name,on,action,allowed:w.allowed}]
    })
    assert.deepEqual(result.strategyViolations,invalid)
  } else assert.equal(result.strategyViolations,null)

  // Check membership and minimality directly by deleting each vertex.
  const obstruction = (edge,qs) => {
    if (complete(qs)) return assert.equal(edge,null)
    const rows = edge.worlds.map(w => worlds.find(s => w.name===s.name))
    assert.deepEqual(edge.worlds,rows.map(w => ({
      name:w.name,allowed:w.allowed,on:signature(w,qs)
    })))
    assert.ok(rows.length && uniform(rows,qs) && common(rows).length===0)
    for (const r of rows) assert(common(rows.filter(x => x!==r)).length)
    if (worlds.some(w => !w.allowed.length)) assert.equal(rows.length,1)
    else if (worlds.some(w => worlds.some(t => uniform([w,t],qs) && !common([w,t]).length)))
      assert.equal(rows.length,2)
    const possible = names.filter(q => !qs.includes(q) && !uniform(rows,[q]))
    const best = possible.filter(q => !possible.some(t => dominates(cost([t]),cost([q]))))
    assert.deepEqual(edge.witnesses,best.map(probe => ({
      probe,cost:cost([probe]),answers:rows.map(w => signature(w,[probe])[0])
    })))
  }
  obstruction(result.counterexample,observed)
  obstruction(result.unresolved,[...observed,...names.filter(q => !observed.includes(q))])

  const trace = (plan,base) => {
    const chosen = [...base]
    for (const {add,conflict} of plan.steps) {
      const rows = conflict.map(n => worlds.find(w => w.name===n))
      assert.ok(uniform(rows,chosen) && !common(rows).length)
      assert.ok(!chosen.includes(add) && !uniform(rows,[add]))
      chosen.push(add)
    }
    assert.deepEqual(chosen.slice(base.length).sort(),[...plan.probes].sort())
    assert.deepEqual(plan.cost,cost(plan.probes))
    return complete(chosen)
  }
  assert.equal(trace(result.greedy,observed),status!=='blocked')
  assert.equal(result.greedy.complete,status!=='blocked')
  for (const [base,front] of [[[],result.bases],[observed,result.extensions]]) {
    const pool = names.filter(n => !base.includes(n))
    const valid = []
    for (let i=0; i<2**pool.length; i++) {
      const qs = pool.filter((_,j) => i & (1<<j))
      if (complete([...base,...qs])) valid.push(qs)
    }
    const expected = valid.filter(x => !valid.some(y => dominates(cost(y),cost(x)) ||
      (y.length < x.length && subset(y,x))))
    assert.deepEqual(front.map(p => p.probes.join()).sort(),expected.map(p => p.join()).sort())
    for (const p of front) {
      assert(trace(p,base))
      const qs = [...base,...p.probes]
      const groups = partition(qs)
      assert.equal(groups.length,p.policy.length)
      for (const group of groups) {
        const bits = signature(group[0],qs)
        const cell = p.policy.find(c => c.on.join() === bits.join())
        assert.deepEqual(cell.support,group.map(w => w.name))
        assert.deepEqual(cell.allowed,common(group))
        assert.equal(cell.action,common(group)[0])
      }
    }
  }
}

const example = name => JSON.parse(readFileSync(new URL('../examples/'+name+'.json',import.meta.url)))
const triple = example('hyperedge')
const trap = example('greedy-trap')
const fixed = [
  triple, trap,
  {...triple,observed:['split-x'],strategy:[{on:[true],action:'C'}]},
  {...triple,probes:[],worlds:triple.worlds.map(w => ({...w,answers:[]}))},
  {...trap,worlds:[{...trap.worlds[0],allowed:[]}]},
  {...trap,probes:trap.probes.map(q => ({...q,cost:[0,0,0]}))},
  example('ms-basis'),
  {...triple,observed:['split-y','split-x'],strategy:[
    {on:[false,true],action:'A'}, {on:[true,false],action:'B'}, {on:[false,false],action:'C'}
  ]},
  {...triple,probes:triple.probes.map(q => ({...q,cost:[0,0,0]}))},
  {...trap,observed:['narrow']},
]
const pinned = solve(fixed)
fixed.forEach((r,i) => check(r,pinned[i]))
assert.deepEqual(pinned[1].greedy.cost,[3,3,0])
assert.deepEqual(pinned[1].extensions.map(p => p.cost),[[2,2,0]])
assert.equal(pinned[2].status,'complete')
assert(pinned[2].strategyViolations.length)
assert.equal(pinned[3].unresolved.worlds.length,3)
assert.equal(pinned[4].unresolved.worlds.length,1)
assert.deepEqual(pinned[5].bases.map(x => x.probes),[['broad']])
assert.equal(pinned[6].bases.length,3)
assert.equal(pinned[6].strategyViolations.length,7)
assert.equal(pinned[7].status,'complete')
assert.deepEqual(pinned[7].strategyViolations,[])
assert.deepEqual(pinned[7].extensions.map(x => x.probes),[[]])
assert.equal(pinned[8].bases.length,3)
assert.deepEqual(pinned[9].extensions.map(x => x.probes),[['broad']])
for (const invalid of [
  {...trap,observed:['missing']},
  {...trap,worlds:[]},
  {...trap,probes:[...trap.probes,trap.probes[0]]},
  {...trap,probes:[{name:'x',cost:[0]}]},
  {...trap,worlds:[{name:'y',allowed:['patch'],answers:[true,null]}]},
  {...trap,strategy:[{on:[],action:'keep'},{on:[],action:'patch'}]},
]) solve(invalid,true)

let seed = 2701
const draw = n => {
  seed = (Math.imul(1664525,seed)+1013904223)>>>0
  return Math.floor(seed/2**32*n)
}
const randomCases = Array.from({length:250},()=>{
  const actions = ['A','B','C','D'].slice(0,1+draw(4))
  const probes = Array.from({length:draw(7)},(_,i)=>({name:'q'+i,cost:[draw(4),draw(3),draw(2)]}))
  const observed = probes.map(p=>p.name).filter(()=>draw(3)===0).reverse()
  const worlds = Array.from({length:1+draw(7)},(_,i)=>{
    const allowed = actions.filter(()=>draw(2))
    if(!allowed.length && draw(8)) allowed.push(actions[draw(actions.length)])
    return {name:'s'+i,allowed,answers:probes.map(()=>!!draw(2))}
  })
  return {actions,worlds,observed,probes}
})
const got = solve(randomCases)
randomCases.forEach((r,i)=>check(r,got[i]))
console.log(`OK: ${fixed.length} regression cases, 6 invalid inputs, ${randomCases.length} seeded cross-checks against all subsets`)
