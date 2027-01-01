import FastLDMI.Audit.CallTree.Assembly

/-! # Forgetting the constructor log gives exactly the paid entry operation -/

namespace FastLDMI.CallTree
open Numeric Numeric.Dispatch Numeric.Entry Steps
set_option maxHeartbeats 250000
set_option synthInstance.maxSize 2200
set_option maxRecDepth 3500

variable {K X : Type} [Field K] {m i : ℕ} {C : StorageOps m i K X}
  {E : ChartEngine m i K X} {h : 0 < m}


open StorageOps

def initial (C : StorageOps m i K X) (h : 0 < m) :
    Source m i K X → ChartNode m i X → ℕ → Prop
  | .first x => C.FirstRun h x
  | .next x => C.CarryRun x

namespace Material
variable {s : Source m i K X} {n : ℕ} {y : ChartNode m i X}

theorem reconstruct (r : initial C h s y n) :
    ∃ a : Material C h s, a.output = y ∧ a.time = n := by
  cases s with
  | first x =>
    change C.FirstRun h x y n at r
    cases r with
    | @run _ v t p =>
      let a : Paid C.mount ((signSeed h x).value,x.2) :=
        ⟨v,t,by rw [(signSeed_exact h x).1]; exact p⟩
      refine ⟨.first x a,?_,?_⟩
      · change Node.mk (signSeed h x).value.tree v = _
        rw [(signSeed_exact h x).1]
      · rw [time_eq]
        change 0+0+9+(signSeed h x).events.length+t = _
        rw [(signSeed_exact h x).2]
        rfl
  | next x =>
    change C.CarryRun x y n at r
    cases r with
    | @run _ v f k t p q =>
      let u : Paid C.forest x.2.2.raw := ⟨f,k,p⟩
      let a : Paid C.mount ((carrySeed x f).value,x.1.2) :=
        ⟨v,t,by rw [(carrySeed_exact x f).1]; exact q⟩
      refine ⟨.next x u a,?_,?_⟩
      · change Node.mk (carrySeed x f).value.tree v = _
        rw [(carrySeed_exact x f).1]
      · rw [time_eq]
        change 12+k+9+(carrySeed x f).events.length+t = _
        rw [(carrySeed_exact x f).2]
        simp only [carryClock,mountClock,Nat.add_assoc]
        rfl

theorem erase (a : Material C h s) : initial C h s a.output a.time := by
  rw [time_eq]
  cases a with
  | first x p =>
    obtain ⟨v,t,u⟩ := p
    rw [(signSeed_exact h x).1] at u
    change C.FirstRun h x ⟨(signSeed h x).value.tree,v⟩
      (0+0+9+(signSeed h x).events.length+t)
    rw [(signSeed_exact h x).1,(signSeed_exact h x).2]
    exact .run u
  | next x r p =>
    obtain ⟨v,t,u⟩ := p
    rw [(carrySeed_exact x r.result).1] at u
    change C.CarryRun x ⟨(carrySeed x r.result).value.tree,v⟩
      (12+r.ticks+9+(carrySeed x r.result).events.length+t)
    rw [(carrySeed_exact x r.result).1,(carrySeed_exact x r.result).2]
    simp only [Nat.add_assoc]
    have v := CarryRun.run (C:=C) (x:=x) r.run u
    simp only [carryClock,mountClock,Nat.add_assoc] at v
    exact v

end Material

end FastLDMI.CallTree
