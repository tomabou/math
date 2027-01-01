import FastLDMI.Window.Cache.Offer

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}
variable {y y₁ : Notebook V K}
variable {h : V} {o : Option (Option V)}
variable {w : V → Record V} {keep : V → Bool} {b₀ : Record V}

namespace Desk

def stir (d : Desk V K) (e : Bank V K) (p : Keys V) (h i : V) (a : Option V) :=
  let k := if i = h then (⟨some a,steps [.read,.write,.write]⟩ :
    Result (Option (Option V))) else d.lookup e p h
  let x := d.wake e.hub i (some a) k.value
  (⟨x.value,k.cost+x.cost+steps [.read,.read,.jump,.read,.read,.read,.read,.jump,
    .read,.write,.read,.read,.read,.read,.read,.write,.read,.read,.jump,.read,.write]⟩ :
    Result (Desk V K))

def notify (d : Desk V K) (e : Bank V K) (p : Keys V) (w : V → Record V) (h : V) :=
  let r := if e.hub h = h ∧ d.mode e.hub h = .off then
      match (w h).hit with
      | none => (⟨d,steps [.read,.write]⟩ : Result (Desk V K))
      | some (i,a) => d.stir e p h i a
    else ⟨d,steps [.read,.write]⟩
  (⟨r.value,r.cost+steps [.read,.read,.read,.read,.jump,.read,.read,.read,.read,.read,.jump,
    .read,.read,.jump,.read,.read,.jump,.read,.jump,.read,.read,.read,.jump,.read,.read,.read,
    .read,.read,.read,.jump,.read,.write]⟩ : Result (Desk V K))

def coverAll (e : Bank V K) (p : Keys V) (w : V → Record V) :
    List V → Desk V K → Result (Desk V K)
  | [],d => ⟨d,steps [.read,.jump,.read,.write]⟩
  | h::l,d =>
    let x := d.notify e p w h
    let y := coverAll e p w l x.value
    ⟨y.value,x.cost+y.cost+steps [.read,.jump,.read,.read,.read,.read,.read,.read,.jump,.read,
      .write,.read,.read,.read,.read,.read,.jump,.read,.write]⟩

end Desk

structure Seen (M : Model D) (q : V → ℤ) (c : ℤ) (p : Keys V) (R : Finset V)
    (g : V → ℕ) (w : V → Record V) (l : List V) (s : State V K) (d : Desk V K) : Prop where
  valid : Context M q c p s
  plays : d.Plays D s R p
  frozen : Registry D s g w
  todo : Notified D s l

structure Notice (D : Data V K) (w : V → Record V) (s t : State V K) : Prop where
  step : Evolve D s t
  price : ∀ q A B, Progress q s t A B
  claim : ∀ j, Gliding.claim D t w j ≤ Gliding.claim D s w j
  stamp : t.stamp = s.stamp

theorem Notice.refl (s : State V K) (D : Data V K) (w : V → Record V) : Notice D w s s :=
  ⟨Evolve.stay _ _,fun q A B => Progress.same ..,fun _ => le_rfl,rfl⟩

theorem Notice.trans {r : State V K} (u : Notice D w s t) (v : Notice D w t r) :
    Notice D w s r :=
  ⟨u.step.then_go v.step,fun _ _ _ => ((u.price _ _ _).chain (v.price _ _ _)).1,
    fun j => (v.claim j).trans (u.claim j),v.stamp.trans u.stamp⟩

theorem Notice.wake (v : s.Valid M) (z : s.starts i) : Notice D w s (s.wake D i) := by
  refine ⟨Evolve.step (.wake i z),?_,claim_mono v z,rfl⟩
  intro q A B
  have r := Power.star (a := A) (b := B) (l := []) v z (by simp) (by simp)
  exact ⟨by omega,le_rfl⟩

end
end FastLDMI.Gliding
