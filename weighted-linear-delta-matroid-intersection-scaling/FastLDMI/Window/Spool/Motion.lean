import FastLDMI.Window.Spool.Drop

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
  {a p : Slot V K} {s s' : Live V K}namespace Twin
variable {t t' : Twin V K}

structure Event (c : Bool) (g : V → V) (T : V → Prop) (n b : ℕ)
    (t t' : Twin V K) (a : Slot V K) : Prop where
  busy : Busy c g T n b t'
  events : t'.events = a::t.events
  turns : t'.turns b = t.turns b

theorem combine (u : Sync t b) (x : Entry c g T n b t.contact s a)
    (y : Entry c g T n b t.echo s' a) : Event c g T n b t ⟨s,s'⟩ a :=
  ⟨⟨⟨y.tape.trans ((congrArg (a::·) u.track).trans x.tape.symm),
    y.turns.trans (u.clock.trans x.turns.symm)⟩,x.free,y.free⟩,x.tape,x.turns⟩

def down (v : Axis V) (t : Twin V K) (a : Slot V K) (r : V) (J : Finset V) (Z : Matrix V V K) :=
  let u := pushB v t.contact a J Z
  let x := pushX v t.echo a r
  (⟨⟨u.value,x.value⟩,u.cost+x.cost+steps [.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.write,.write,.write]⟩ :
    Result (Twin V K))

theorem down_ok (y : Busy false m R v.len b t) (q : Pass false m g R T a)
    (h : t.events.length < 10*(v.len+1)) (u : J ⊆ a.zone) (p : Rack.Frame a.zone J Z)
    (r : V) (e : ℕ) :
    let z := down v t a r J Z
    Event false g T v.len b t z.value a ∧ z.value.main = a.effect true t.main + Z ∧
      z.value.forms = a.effect false (t.forms + Add.single r a.hub) ∧
      t.paid v.len b (e+600) + z.cost ≤ z.value.paid v.len b (e+600) +
        200*(v.len+1+a.zone.card*J.card) := by
  obtain ⟨l,z,i⟩ := pushB_ok (Z:=Z) y.left q h u p e
  obtain ⟨l',z',i'⟩ := pushX_ok y.right q (by rw [y.track]; exact h) r e
  refine ⟨combine y.toSync l l',z,z',?_⟩
  simp only [down,paid,steps,List.length_cons,List.length_nil]
  omega

def up (v : Axis V) (t : Twin V K) (a : Slot V K) :=
  let u := Session.emit v true t.contact a
  let x := Session.emit v false t.echo a
  (⟨⟨u.value,x.value⟩,u.cost+x.cost+steps [.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.write,.write,.write]⟩ :
    Result (Twin V K))

theorem up_ok (y : Busy true m R v.len b t) (q : Pass true m g R T a)
    (h : t.events.length < 10*(v.len+1)) (e : ℕ) :
    let z := up v t a
    Event true g T v.len b t z.value a ∧ z.value.main = a.effect true t.main ∧
      z.value.forms = a.effect false t.forms ∧
      t.paid v.len b (e+600) + z.cost ≤ z.value.paid v.len b (e+600)+19 := by
  obtain ⟨l,i⟩ := Session.emit_ok y.left.hot (y.left.accept q h) true
  obtain ⟨l',i'⟩ := Session.emit_ok y.right.hot
    (y.right.accept q (by rw [y.track];exact h)) false
  refine ⟨combine y.toSync ⟨y.left.used q l,l.tape,l.turns⟩
    ⟨y.right.used q l',l'.tape,l'.turns⟩,l.table,l'.table,?_⟩
  have := emit_paid l e
  have := emit_paid l' e
  simp only [up,paid,steps,List.length_cons,List.length_nil]
  omega

end Twin

end Spool

end
end FastLDMI.Gliding
