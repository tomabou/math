import FastLDMI.Audit.CallTree.Price

/-! # Equivalent paid execution on arbitrary call inputs -/

namespace FastLDMI.CallTree
open Numeric Numeric.Dispatch Numeric.Entry Steps
set_option maxHeartbeats 250000
set_option synthInstance.maxSize 2200
set_option maxRecDepth 3500

variable {K X : Type} [Field K] {m i : ℕ} {C : StorageOps m i K X}
  {E : ChartEngine m i K X} {h : 0 < m}


def invocation (C : StorageOps m i K X) (E : ChartEngine m i K X) (h : 0 < m) :
    Source m i K X → Reply m i X → ℕ → Prop
  | .first x => ((C.entries h).program E).first x
  | .next x => ((C.entries h).program E).next x

variable {s : Source m i K X} {y : Reply m i X} {t : ℕ}

theorem invocation_unfold :
    invocation C E h s y t ↔ ∃ a u v, initial C h s a u ∧
      (C.entries h).finish E a y v ∧ t = u + v + 1 := by
  cases s <;> rfl

theorem Child.erase (d : Child C E h s) : invocation C E h s d.reply d.time := by
  rw [invocation_unfold,Child.time_eq,Child.reply_eq]
  refine ⟨d.start.output,d.start.time,_,d.start.erase,?_,rfl⟩
  refine ⟨d.last,(tally d.numerical).total,_,⟨_,d.path.erase,rfl⟩,?_,rfl⟩
  refine ⟨(d.last,d.read.result),2+d.read.ticks+2,4,?_,⟨rfl,rfl⟩,rfl⟩
  exact ⟨d.read.result,2+d.read.ticks,StorageOps.ReadRun.run d.read.run,rfl,rfl⟩

theorem invocation_iff : invocation C E h s y t ↔
    ∃ d : Child C E h s, d.reply = y ∧ d.time = t := by
  refine ⟨?_,by rintro ⟨d,rfl,rfl⟩; exact d.erase⟩
  rw [invocation_unfold]
  rintro ⟨a,u,v,p,q,rfl⟩
  obtain ⟨b,rfl,rfl⟩ := Material.reconstruct p
  obtain ⟨z,w,t,⟨k,e,rfl⟩,q,rfl⟩ := q
  obtain ⟨l,run,rfl⟩ := Digit.exists e
  obtain ⟨g,t,j,⟨r,w,rq,rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩ := q
  change C.ReadRun z r w at rq
  cases rq with
  | @run _ _ n read =>
    let d : Child C E h s := ⟨b,z,l,run,⟨r,n,read⟩⟩
    exact ⟨d,d.reply_eq,d.time_eq⟩

theorem invocation_unique (det : C.Determinate) (phys : Numeric.Deterministic E.op)
    (q : invocation C E h s y t) :
    ∃! d : Child C E h s, d.reply = y ∧ d.time = t := by
  obtain ⟨d,p⟩ := invocation_iff.mp q
  exact ⟨d,p,fun b _ => b.unique d det phys⟩

end FastLDMI.CallTree
