import FastLDMI.Global.Finder.Touch

/-! # Payment of the price intervals by the selected pair at a heavy child -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

namespace Shadow
open Heavy
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {k h p i j : V} {s : Slots V} {B : Matrix V V K} {f : V → K}
    {q r : V → ℤ} {l : ℤ} {γ L : ℕ} {v : Axis V}
    {E X A D T : Matrix V V K} {φ η : V → K} {t : V → ℤ}
    {u : Record V K} {m : Heavy.Machine V K}

def charge (q : V → ℤ) (i h y : V) :=
  level (q h - q i) (q y - q i)

def paidBy (q : V → ℤ) (h i : V) (a l : ℤ) :=
  q i = q h ∨ (a ≤ q i ∧ q i ≤ a+2*l)

variable {a : ℤ} {y : V}
    (z : Problem s B f h q a) (e : Issued k s B f h q a u m γ)
    (w : Flow k s B f h q a u m) (pos : 0 < l)
    (n : i ∉ m.special) {J : Finset V} (r₀ : Witness s B f q u m j J)
    (b : j ≠ k) (c : y ∈ J) (d : s.hub y = h)

include z e r₀ pos n b c d in
theorem step_charge (sml : J.card - 1 < 1) :
    charge q i h y ≤ charge (grow m.price k l) i k j ∧
    (paidBy q h i a l → charge q i h y < charge (grow m.price k l) i k j) := by
  have eq : J = {y} := eq_singleton_iff_unique_mem.mpr
    ⟨c,fun _ t => card_le_one.mp (show J.card ≤ 1 by omega) _ t _ c⟩
  obtain ⟨_,x,pass,_,_,pure⟩ := r₀
  rw [eq] at pass
  have a' : (a = q h ∧ m.price j = q y) ∨ (a = q y ∧ m.price j = q h) := by
    rcases Heavy.crossed pass with ⟨g,e⟩|⟨g,e⟩ <;> rw [d] at *
    · exact .inl ⟨(z.row _ g).symm,(pure _ e).symm⟩
    exact .inr ⟨(z.row _ g).symm,(pure _ e).symm⟩
  have y' : (a-q i = q h-q i ∧ m.price j-q i = q y-q i) ∨
      (a-q i = q y-q i ∧ m.price j-q i = q h-q i) := by omega
  have d' := change_level pos y'
  obtain ⟨_,_,p⟩ := e.compact
  have i' : i ≠ k := fun v => n (v.symm ▸ p.blank)
  have t : charge (grow m.price k l) i k j =
      level (a-q i+2*l) (m.price j-q i) := by
    simp only [charge,grow,if_pos rfl,ite_true,if_neg i',if_neg b,e.level i n,e.pivot]
    congr 1 <;> omega
  rw [t]
  exact ⟨d'.1, fun g => d'.2 (by unfold paidBy at g;omega)⟩

end Shadow

end
end FastLDMI.Global.Finder
