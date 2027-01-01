import FastLDMI.Window.Spool.Twin

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Conform
noncomputable section
namespace Spool
open MM Queue Session Arms.Dag
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {C H J : Finset V} {m g : V → V} {q : V → ℤ}
  {l : ℤ} {f : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N' L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e N : ℕ}
  {d : MM.Bank} {ε α : ℝ} {c u : Bool} {R T : V → Prop}
  {a p : Slot V K} {s s' : Live V K}
/-- Register the old stored fan in reverse direction, then restore
the local low-level contact on both strips touching light children. -/
def pushB (v : Axis V) (s : Live V K) (a : Slot V K) (J : Finset V) (Z : Matrix V V K) :=
  let l := Session.emit v true s a
  let x := Session.Add.add v l.value a.zone J Z
  (⟨x.value,l.cost+x.cost+steps [.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.write,.write]⟩ : Result (Live V K))

/-- A unit marker is added at an unused reference before cancelling
the ordinary branch. This records the old fan in the evolving basis. -/
def pushX (v : Axis V) (s : Live V K) (a : Slot V K) (r : V) :=
  let y := Add.one s r a.hub
  let x := Session.emit v false y.value a
  (⟨x.value,y.cost+x.cost+steps [.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.write,.write]⟩ : Result (Live V K))

structure Entry (c : Bool) (g : V → V) (T : V → Prop) (n b : ℕ)
    (s s' : Live V K) (a : Slot V K) : Prop where
  free : Free c g T n b s'
  tape : s'.events = a::s.events
  turns : s'.turns b = s.turns b

theorem pushB_ok (y : Free c m R v.len b s) (q : Pass c m g R T a)
    (h : s.events.length < 10*(v.len+1)) (u : J ⊆ a.zone) (p : Rack.Frame a.zone J Z)
    (e : ℕ) :
    let z := pushB v s a J Z
    Entry c g T v.len b s z.value a ∧ z.value.table true = a.effect true (s.table true) + Z ∧
      bill s v.len b (e+600) + z.cost ≤ bill z.value v.len b (e+600) +
        140*(v.len+1+a.zone.card*J.card) := by
  obtain ⟨l,vv⟩ := Session.emit_ok y.hot (y.accept q h) true
  obtain ⟨r,i⟩ := Add.add_ok (Y:=Z) v (Session.emit v true s a).value u p
  simp only [pushB,r,steps,List.length_cons,List.length_nil]
  refine ⟨⟨(y.used q l).put _,l.tape,l.turns⟩,?_,?_⟩
  · rw [Add.table,l.table]
  have := emit_paid l e
  change _ ≤ bill (Session.emit v true s a).value _ _ _ + _
  omega

theorem pushX_ok (y : Free c m R v.len b s) (q : Pass c m g R T a)
    (h : s.events.length < 10*(v.len+1)) (r : V) (e : ℕ) :
    let z := pushX v s a r
    Entry c g T v.len b s z.value a ∧
      z.value.table false = a.effect false (s.table false + Add.single r a.hub) ∧
      bill s v.len b (e+600) + z.cost ≤ bill z.value v.len b (e+600)+39 := by
  obtain ⟨u,w⟩ := Add.one_ok s r a.hub
  let x := s.tray.base + Add.single (K:=K) r a.hub
  have j := y.put x
  obtain ⟨l,vv⟩ := Session.emit_ok j.hot (j.accept q h) false
  simp only [pushX,u,steps,List.length_cons,List.length_nil]
  refine ⟨⟨j.used q l,l.tape,l.turns⟩,?_,?_⟩
  · rw [l.table,Add.table]
  have i : bill s v.len b (e+600) + (100*(v.len+1)*(2*b+1)+12) ≤
      bill (Session.emit v false (Add.put s x) a).value v.len b (e+600) := emit_paid l e
  unfold x at i vv
  omega

end Spool

end
end FastLDMI.Gliding
