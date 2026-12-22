// Replay recorded decisions with the Lean reviewer, then test the recorded
// edits against local, version-matched npm sources. No model or network calls.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {spawnSync} from 'node:child_process'
import {dirname, join, resolve} from 'node:path'
import {fileURLToPath} from 'node:url'
import {runInNewContext} from 'node:vm'
import {tasks} from './tasks.mjs'
import {holdout} from './holdout.mjs'
import {extra} from './record/probes.mjs'

const record = file => readFileSync(new URL('./record/'+file,import.meta.url),'utf8')
const proposals = JSON.parse(record('proposals.json'))
const outcomes = JSON.parse(record('outcomes.json'))
const edits = JSON.parse(record('edits.json'))
const keys = ['extra','a','b']
const exe = fileURLToPath(new URL('../../.lake/build/bin/gate'+(process.platform==='win32'?'.exe':''),import.meta.url))
function solve(input,review=true,invalid=false){
  const r=spawnSync(exe,review?['--review']:[],{input:JSON.stringify(input),encoding:'utf8'})
  if(r.error) throw r.error
  if(invalid) return assert.equal(r.status,1)
  assert.equal(r.status,0,r.stderr)
  return JSON.parse(r.stdout)
}

const row=(name,bits)=>({name,answers:[...bits].map(b=>b==='1'),allowed:[bits==='111'?'keep':'patch']})
const universe=Array.from({length:8},(_,i)=>{
  const bits=i.toString(2).padStart(3,'0')
  return row('challenge-'+bits,bits)
})
const requests=tasks.map(({id})=>{
  assert.equal(proposals[id].probe,extra[id].toString())
  return {
    actions:['keep','patch'],probes:keys.map(name=>({name,cost:[1,1,0]})),horizon:3,
    worlds:proposals[id].worlds.map(w=>row(w.name,w.bits)),challengers:universe,
  }
})
const run=(plan,answers)=>{
  const path=[]
  while(plan.probe){
    const k=keys.indexOf(plan.probe)
    assert(k>=0)
    path.push(keys[k])
    plan=plan[answers[k]]
  }
  return {path,action:plan.commit??'blocked',support:plan.support}
}

const reviewed=solve(requests)
const initial=solve(requests.map(({challengers,...r})=>r),false)
let witnesses=0, wrong=0, initialHoles=0
for(const [i,r] of reviewed.entries()){
  const req=requests[i]
  assert.equal(r.status,'observe')
  assert.equal(r.checked,req.worlds.length+8)
  assert.deepEqual(r.counterexamples.map(x=>x.witness),outcomes[i].added)
  for(const {witness,rejected} of r.counterexamples){
    const w=universe.find(x=>x.name===witness)
    const decision=run(rejected,w.answers).action
    assert(!w.allowed.includes(decision))
    witnesses++
    if(decision!=='blocked') wrong++
  }
  for(const w of universe){
    const result=run(r.plan,w.answers)
    assert(result.support.includes(w.name))
    assert(w.allowed.includes(result.action))
    if(!w.allowed.includes(run(initial[i].frontier[0].plan,w.answers).action)) initialHoles++
  }
}
console.log({witnesses,wrong,initialHoles,checkedPatterns:8*tasks.length})
// Contradictory, indistinguishable testimony, missing capability, duplicate name.
const basic={actions:['keep','patch'],probes:[{name:'a',cost:[1,1,0]}],
  worlds:[{name:'declared',answers:[true],allowed:['keep']}],horizon:1}
const check=(answers,allowed=['patch'])=>solve({...basic,challengers:[{name:'other',answers,allowed}]})
assert.equal(check([true]).status,'blocked')
assert.equal(check([null]).status,'blocked')
assert.equal(check([false]).status,'observe')
assert.equal(check([false],['keep']).status,'commit')
solve({...basic,challengers:basic.worlds},true,true)
solve(basic,true,true)
solve({...basic,challengers:[]},false,true)

const score={}
for(const arm of Object.keys(edits)){
  const log=record(arm+'.jsonl').trim().split(/\r?\n/).map(x=>JSON.parse(x))
  const reads=log.filter(x=>x.bytes!=null)
  const probes=log.filter(x=>x.verify===false)
  const verified=log.filter(x=>x.verify===true)
  assert.equal(verified.length,30)
  assert(verified.every(x=>x.ok))
  let irrelevant=0
  for(const {id} of tasks){
    let failed=false
    for(const p of probes.filter(x=>x.id===id)){
      // For a conjunction, a later bit cannot affect keep/patch after the first failure.
      // Smoke is an independent regression check, not a term of the decision.
      if(failed||p.event==='smoke') irrelevant++
      if(!p.ok && p.event!=='smoke') failed=true
    }
  }
  score[arm]={
    distinctFiles:new Set(reads.map(x=>x.event+x.id)).size,reads:reads.length,
    bytes:reads.reduce((s,x)=>s+x.bytes,0),preChecks:probes.length,irrelevant,
    verification:verified.length,edits:Object.keys(edits[arm]).length,wallMs:log.at(-1).time-log[0].time,
  }
}
console.table(score)
if(process.argv.includes('--model-only')) process.exit(0)

const base=process.env.PILOT_MODULES || resolve(dirname(process.execPath),'node_modules/npm/node_modules')
function apply(src,delta){
  if(!delta) return src
  const lines=src.match(/[^\n]*\n|[^\n]+$/g)
  let at=0,out=''
  for(const op of delta){
    if(typeof op==='string') out+=op
    else {
      if(op>0) out+=lines.slice(at,at+op).join('')
      at+=Math.abs(op)
    }
  }
  assert.equal(at,lines.length)
  return out
}
// Only trusted local library releases and reviewed patches are executed.
function load(src){
  const module={exports:{}}
  // The submitted probes supply host RegExp objects to balanced-match.
  runInNewContext(src,{module,exports:module.exports,RegExp,process:{platform:process.platform}},{timeout:1500})
  return module.exports
}
function test(f,probe){
  try{return probe(f)===true}catch{return false}
}
const readings=(t,f)=>[extra[t.id],t.a,t.b].map(p=>test(f,p))
let direct=0,originalErrors=0,shortCircuit=0
for(const [i,t] of tasks.entries()){
  const dir=join(base,t.id)
  assert.equal(JSON.parse(readFileSync(join(dir,'package.json'),'utf8')).version,t.version)
  const src=readFileSync(join(dir,t.entry),'utf8').replaceAll('\r\n','\n')
  const orig=load(src)
  const bits=readings(t,orig)
  const decision=run(reviewed[i].plan,bits)
  assert.deepEqual(decision.path,outcomes[i].history,t.id)
  assert.equal(decision.action,outcomes[i].action)
  if(decision.action==='patch') direct++
  if(run(initial[i].frontier[0].plan,bits).action!==decision.action) originalErrors++
  shortCircuit+=bits[1]?2:1
  for(const [arm,changes] of Object.entries(edits)){
    const spec=changes[t.id]
    const delta=spec?.sameAs?edits[spec.sameAs][t.id]:spec
    assert.equal(Boolean(delta),decision.action==='patch')
    const after=apply(src,delta)
    const f=load(after)
    for(const probe of [t.a,t.b,t.smoke,extra[t.id],...holdout[t.id]])
      assert(test(f,probe),arm+' '+t.id+' '+probe)
    // Two post-hoc mutants, one detectable, one outside the diagnostic vocabulary.
    if(arm==='gated' && t.id==='path-key'){
      const mutant=load(src.replace("key.toUpperCase() === 'PATH'","key === 'PATH'"))
      const observed=readings(t,mutant)
      assert.deepEqual(observed,[true,false,true])
      assert.equal(run(initial[i].frontier[0].plan,observed).action,'keep')
      assert.equal(run(reviewed[i].plan,observed).action,'patch')
    }
    if(arm==='gated' && t.id==='ms'){
      const mutant=load(after.replace('(-?', '(-?(?!\\.)'))
      assert.equal(run(reviewed[i].plan,readings(t,mutant)).action,'keep')
      assert(!test(mutant,holdout.ms[0]))
    }
  }
}
console.log({patchesPerArm:direct,initialErrorsOnRealInputs:originalErrors,publicShortCircuitChecks:shortCircuit})
console.log('All three arms passed 30 public, 10 agent-designed and 30 additional checks each. Both mutation controls reproduced.')
