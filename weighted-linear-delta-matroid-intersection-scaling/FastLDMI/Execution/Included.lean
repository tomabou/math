import FastLDMI.ReductionPrices
import LDMI.Run

/-!
# A paid comparison of two bit tables in the decoder

The inclusion test in the recovery of a public solution is made by
checking an implication at each index. Both bounds on the event trace
include the traversal even on early failure.
-/

namespace FastLDMI.Reduction.Padding.Edit
open LDMI

variable {V K W Γ A : Type}

theorem ticks_lower (step : A → V → Counted A) (l : List V) (a : Counted A) :
    a.time + 3*l.length ≤ (l.foldl (Counted.tick step) a).time := by
  induction l generalizing a with
  | nil => simp
  | cons i l ih =>
    have q := ih (Counted.tick step a i)
    rw [List.foldl_cons,List.length_cons]
    change a.time+((step a.value i).time+3)+3*l.length ≤ _ at q
    omega

theorem scan_lower {d : Axis V} (k : LoopBound d) (s : LDMI.Layout K W A)
    (u : Counted A) (f : A → V → Counted A) :
    1+3*d.len ≤ (Counted.scan k s u f).time := by
  have q := ticks_lower f k.indices ⟨u.value,1,0⟩
  rw [k.full] at q
  simp only [Counted.scan,k.full,Axis.len]
  exact q.trans (Nat.le_add_left ..)

variable [Field K] [DecidableEq K] [Field W] [LinearOrder W] {m : Scale K W}
  {a b : ℕ} {s : Γ × V → Prop}

/-- The two Boolean complements do not change the visit count. -/
theorem all_lower (p : Test m a b s) (v : Range m V) (x : Γ) :
    1+3*v.axis.len ≤ ((p.all v).prog.code.run x).time := by
  let e := Prog.arg m (Γ × Bool × V)
  let body := ((e.fst.pair e.snd.snd).seq p.neg.prog).cond (Prog.lit m _ true) e.snd.fst
  have u := scan_lower v.limit (SpaceOf.bit m).layout ((Prog.lit m Γ false).code.run x)
    (fun z i => body.code.run (x,z,i))
  change 1+3*v.axis.len ≤ ((p.neg.any v).prog.code.run x).time at u
  exact u.trans (Nat.le_add_right _ 1 |>.trans (Nat.le_add_right _ _))

variable {m₀ : Scale K ℚ} [DecidableEq V]

theorem included_lower (v : Range m₀ V) (S T : Finset V) :
    1+3*v.axis.len ≤ ((included v).prog.code.run (S,T)).time := by
  let e := Prog.arg m₀ ((Finset V × Finset V) × V)
  let p := (e.snd.mem v e.fst.fst).imp (e.snd.mem v e.fst.snd)
  exact all_lower p v (S,T)

theorem included_trace (v : Range m₀ V) (S T : Finset V) :
    ∃! r : Execution Bool, (included v).prog.code.Exec (S,T) r ∧
      (r.value = true ↔ S ⊆ T) ∧
      1+3*v.axis.len ≤ r.trace.length ∧ r.trace.length ≤ 220*m₀.size := by
  obtain ⟨r,h,uniq⟩ := (included v).prog.code.total (S,T)
  obtain ⟨q,l,_⟩ := Code.limits h
  refine ⟨r,⟨h,?_,?_,?_⟩,fun t f => uniq t f.1⟩
  · rw [q]
    exact (included v).spec (S,T)
  · have b := included_lower v S T
    rw [Code.run_eq h] at b
    exact b
  · simpa only [Scale.cap,pow_one] using l.trans (included v).prog.work

end FastLDMI.Reduction.Padding.Edit
