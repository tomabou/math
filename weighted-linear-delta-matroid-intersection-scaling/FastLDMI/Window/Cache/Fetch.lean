import FastLDMI.Window.Cache.Carry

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

def pulled (m : V → V) (j : V) (u : Contact V) : Contact V :=
  u.filter fun b => decide (m b.1 = j)

theorem pulled_eq (m : V → V) (j : V) (u : Contact V) :
    pulled m j u = select (family m j) u := by
  unfold pulled select
  simp only [family_mem]

def seekHub (C : Clerk V K) (j : V) := C.burst j && decide (C.now.hub (C.past.hub j) = j)

def anchor (C : Clerk V K) (z : Trace V) (j : V) : ℕ :=
  if seekHub C j ∧ z.on (C.past.hub j) then 1 else 0

def keepCut (C : Clerk V K) (y : Notebook V K) (keep : V → Bool)
    (w : V → Record V) (j : V) :=
  if keep j ∧ 0 < (w (C.past.hub j)).cut then y.marks.point (C.past.hub j) else 0

def fetch (C : Clerk V K) (y : Notebook V K) (w : V → Record V)
    (g : V → ℕ) (keep : V → Bool) (p : Keys V) (j : V) : Result (Record V) :=
  let h := C.past.hub j
  if keep j ∧ 0 < (w h).cut then
    let n := y.marks.point h
    let v := if seekHub C j then y.state.lookup C.now p h else ⟨none,steps [.write]⟩
    let r := through y.state.rank C.now.hub h j n v.value
    let a := carry (Roster.rep y.marks.rep) (pulled C.now.hub j (w h).hit)
    ⟨⟨n,correct g h a r⟩,v.cost+steps [
      .read,.read,.read,.read,.write,.read,.read,.jump,.read,.read,.read,.read,.jump,.read,.jump,
      .read,.read,.read,.write,.read,.read,.read,.read,.read,.read,.jump,.read,.read,.read,.read,
      .read,.read,.jump,.read,.jump,.read,.jump,.read,.read,.read,.read,.jump,.read,.write,
      .read,.read,.read,.read,.jump,.read,.jump,.read,.read,.jump,.read,.read,.jump,.read,.read,
      .jump,.read,.write,.read,.read,.read,.jump,.read,.read,.read,.read,.jump,.read,.jump,.read,
      .read,.jump,.read,.read,.read,.read,.jump,.read,.write,.write,.read,.jump,.read,.jump,
      .read,.read,.read,.read,.read,.read,.jump,.read,.write,.read,.write,.read,.write,.write]⟩
  else ⟨reset V,steps [.read,.read,.read,.read,.write,.read,.read,.jump,.read,.read,.read,
    .read,.jump,.read,.jump,.write,.write,.write]⟩

omit [Fintype V] in
theorem fetch_cut (j : V) :
    (fetch C y w g keep p j).value.cut = keepCut C y keep w j := by
  simp only [fetch,keepCut]; split <;> rfl

namespace Warm
variable (u₀ : Warm C z E M q c p κ n P R s y (fun i => (w i).cut))
include u₀

theorem probe_ok (e : D.hub j = j) (v : s.mode j ≠ .full) (a : z.on (E.hub j)) :
    let x := if seekHub C j then (y.state.lookup C.now p (E.hub j)).value else none
    Probe s.rank (y.marks.point (E.hub j)) (Roster.now s D)
      (E.hub j) (family D.hub j) (through s.rank D.hub (E.hub j) j (y.marks.point (E.hub j)) x) := by
  by_cases b : D.hub (E.hub j) = j
  · by_cases r : C.burst j = true
    · have m : seekHub C j = true := by
        simp [seekHub,r,u₀.book.now.hub,u₀.book.past.hub,b]
      simp only [if_pos m,(u₀.operating.program.lookup u₀.book.now u₀.operating.context _).1]
      exact through_ok u₀.clean.valid _ _ _
    have m := Bool.eq_false_iff.mpr r
    simp only [seekHub,m,Bool.false_and,Bool.false_eq_true,if_false,through,if_pos b]
    exact u₀.retained_probe a m v _
  simp only [through,if_neg b]
  exact fun x => (b (family_mem.mp x)).elim

end Warm

end
end FastLDMI.Gliding
