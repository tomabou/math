import NR15.Mouth.Weight

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Mouth

open NR53 NR53.Front NR15.Ridge NR15.Crown Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k m d t l r b u v o i₀ j₀ : ℕ}
  {a : Deck F n} {i j h : Fin n} {χ : Fin n → Bool} {π : Fin n → ℤ}
  {g c : Fin n → ℕ} {N R : ℕ} {ι : Type*} {T : ι → ℝ}
variable {p : Scale} {S U V : Set (Fin n)}

def cut (p : Scale) (a : Deck F n) (g : Fin n → ℕ) (i : Fin n) :=
  Nat.findGreatest (fun d => big p a g i (d-1)) (g i)

theorem bounded (p : Scale) (a : Deck F n) (g : Fin n → ℕ) (i : Fin n) :
    cut p a g i ≤ g i := Nat.findGreatest_le _

theorem Big.of_same (e : d < g i) (y : tip a d j = tip a d i) (l : d < g j)
    (b : big p a g i d) : big p a g j d :=
  ⟨l,by rw [zone,y]; exact b.2⟩

theorem Big.to_cut (e : big p a g i d) : d < cut p a g i := by
  apply Nat.le_findGreatest e.1
  exact e

def Chief (p : Scale) (a : Deck F n) (g : Fin n → ℕ) (h : Fin n) :=
  ∀ i, cut p a g i ≤ cut p a g h

namespace Scope
variable (w : Scope p a χ g t)
include w

theorem all (e : d < g i) : zone a d i ⊆ live g := fun j y =>
  Nat.zero_lt_of_lt (w.frame.full i d e j y)

theorem above (e : big p a g i d) (u₀ : l ≤ d) : big p a g i l :=
  ⟨u₀.trans_lt e.1,e.2.trans_le (monotone (w.table.subset u₀
    (e.1.le.trans (w.frame.short _))))⟩

theorem big_iff : d < cut p a g i ↔ big p a g i d := by
  refine ⟨fun e => ?_,Big.to_cut⟩
  have h : big p a g i (cut p a g i-1) :=
    Nat.findGreatest_of_ne_zero (P:=fun d => big p a g i (d-1)) (n:=g i)
      (m:=cut p a g i) rfl (by omega)
  exact w.above h (by omega)

theorem unique (e : d < cut p a g i) (z : d < cut p a g j) :
    tip a d i = tip a d j := by
  have a₀ := w.big_iff.mp e
  have b₀ := w.big_iff.mp z
  obtain ⟨k,v,y⟩ := overlap (w.all a₀.1) (w.all b₀.1) w.budget a₀.2 b₀.2
  exact v.2.symm.trans y.2

theorem together (e : d < g i) (m₀ : j ∈ zone a d i) :
    d < cut p a g j ↔ d < cut p a g i := by
  have y := w.frame.full i d e j m₀
  rw [w.big_iff,w.big_iff]
  exact ⟨Big.of_same y m₀.2.symm e,Big.of_same e m₀.2 y⟩

theorem pivot (e : d < g i) :
    d < g (tip a d i) ∧ (d < cut p a g (tip a d i) ↔ d < cut p a g i) := by
  have h := w.table.toAligned.member (e.le.trans (w.frame.short i))
  exact ⟨w.frame.full _ _ e _ h,w.together e h⟩

theorem anchor (z : Chief p a g h) (e : d < cut p a g i) :
    h ∈ zone a d i :=
  ⟨(e.trans_le ((z i).trans (bounded ..))).le.trans (w.frame.short _),
    w.unique (e.trans_le (z _)) e⟩
end Scope


end NR15.Mouth
