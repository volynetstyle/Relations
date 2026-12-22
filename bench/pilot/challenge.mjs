// Finite challenger for each pilot case. Only code in the local trial is run.
// Pass --execute after review of the agent's probe functions.
import {tasks} from './tasks.mjs'
import {extra} from './record/probes.mjs'
import {createRequire} from 'node:module'
import {spawnSync} from 'node:child_process'
import {fileURLToPath} from 'node:url'
import {join} from 'node:path'
import {readFileSync,writeFileSync,appendFileSync,existsSync} from 'node:fs'
import assert from 'node:assert/strict'
const require=createRequire(import.meta.url)
const dir=fileURLToPath(new URL('../../.lake/pilot/gated/',import.meta.url))
const binary=fileURLToPath(new URL('../../.lake/build/bin/gate'+(process.platform==='win32'?'.exe':''),import.meta.url))
const read=p=>readFileSync(join(dir,p),'utf8')
const run=process.argv.includes('--execute')
const proposals=JSON.parse(read('proposals.json'))
const keys=['extra','a','b']
const resultPath=join(dir,'certificates.json')
if(run) assert(!existsSync(resultPath),'do not overwrite a recorded trial')
const row=(name,bits)=>{
  assert.match(bits,/^[01]{3}$/)
  return {name,answers:[...bits].map(b=>b==='1'),allowed:[bits==='111'?'keep':'patch']}
}
const universe=Array.from({length:8},(_,i)=>{
  const bits=i.toString(2).padStart(3,'0')
  return row('challenge-'+bits,bits)
})
const states=tasks.map(({id})=>{
  const {worlds}=proposals[id]
  assert(worlds.length>0)
  return {id,added:[],request:{actions:['keep','patch'],probes:keys.map(name=>({name,cost:[1,1,0]})),
    worlds:worlds.map(w=>row(w.name,w.bits)),horizon:3}}
})
function evaluate(plan,get){
  while(plan.probe) plan=plan[get(plan.probe)]
  return plan.commit ?? 'blocked'
}
function audit(plan,s){
  const action=evaluate(plan,key=>s.answers[keys.indexOf(key)])
  return s.allowed.includes(action)?null:{world:s.name,action,required:s.allowed[0]}
}
const start=performance.now()
for(let pending=states; pending.length; pending=pending.filter(s=>!s.plan)){
  const response=spawnSync(binary,[],{input:JSON.stringify(pending.map(s=>s.request)),encoding:'utf8',maxBuffer:16*1024*1024})
  assert.equal(response.status,0,response.stderr)
  const answers=JSON.parse(response.stdout)
  for(const [i,s] of pending.entries()){
    const choice=answers[i].frontier[0]
    assert(choice,'no safe continuation')
    const violation=universe.find(w=>audit(choice.plan,w))
    if(violation){
      assert(!s.request.worlds.some(w=>w.answers.join()===violation.answers.join()))
      s.added.push(audit(choice.plan,violation))
      s.request.worlds.push(violation)
    } else {
      s.plan=choice.plan
      s.worst=choice.budget
    }
  }
}
console.log('Planning + adversarial search (ms)',Math.round(performance.now()-start))
for(const s of states){
  console.log(s.id,'missing witnesses:',s.added.length)
  if(!run) continue
  const t=tasks.find(t=>t.id===s.id)
  const f=require(join(dir,t.id,t.entry))
  // The proposal file is data only. A reviewer must approve each executable probe separately.
  assert.equal(proposals[s.id].probe,extra[s.id].toString())
  const probes={...t,extra:extra[s.id]}
  s.history=[]
  s.action=evaluate(s.plan,key=>{
    let ok=false
    try {ok=probes[key](f)===true} catch {ok=false}
    appendFileSync(join(dir,'events.jsonl'),JSON.stringify({time:Date.now(),event:key,id:t.id,ok,edited:false,verify:false})+'\n')
    s.history.push({key,ok})
    return ok
  })
  s.support=universe.filter(w=>s.history.every(({key,ok})=>w.answers[keys.indexOf(key)]===ok))
  assert(s.support.length>0 && s.support.every(w=>w.allowed.includes(s.action)))
  console.log(' ',s.history,'=>',s.action)
}
if(run) writeFileSync(resultPath,JSON.stringify(states,null,2)+'\n',{flag:'wx'})
