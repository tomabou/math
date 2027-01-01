import WLMI.Transfer.ScalarChange
import WLMI.Trials.BorderRate

/-! # A result and both time bounds for one typed program -/
noncomputable section
namespace WLMI
open LV
variable {K Ω : Type} [Field K] [DecidableEq K] {r n a b t d : ℕ}

abbrev Solver (K : Type) [Field K] [DecidableEq K] (r n : ℕ) (Ω : Type) :=
  Program K (Input K r n) (Output r n) Ω

def Checked (p : Solver K r n Ω) (x : Input K r n) (t d : ℕ) :=
  let _ := p.coins.space
  (∀ w, ∃ y u, p.run x w = (y,u) ∧ Correct x y ∧ u ≤ d) ∧ p.expect x ≤ (t : ℝ)

theorem Checked.of_run [i : Fintype Ω] {p : Solver K r n Ω} {x : Input K r n}
    (h : (∀ w, ∃ y u, p.run x w = (y,u) ∧ Correct x y ∧ u ≤ d) ∧ p.expect x ≤ (t : ℝ)) :
    Checked p x t d := by
  unfold Checked
  rw [Subsingleton.elim p.coins.space i]
  exact h

theorem Checked.weaken {p : Solver K r n Ω} {x : Input K r n}
    (h : Checked p x t d) (ht : t ≤ a) (hd : d ≤ b) : Checked p x a b := by
  refine ⟨fun w => ?_,h.2.trans (by exact_mod_cast ht)⟩
  obtain ⟨y,u,he,hp,hu⟩ := h.1 w
  exact ⟨y,u,he,hp,hu.trans hd⟩

def Inside (S : Subfield K) (x : Input K r n) :=
  ∀ i e, x.1 i e ∈ S ∧ x.2.1 i e ∈ S

def narrow (S : Subfield K) (x : Input K r n) (h : Inside S x) : Input S r n :=
  (fun i e => ⟨x.1 i e,(h i e).1⟩,fun i e => ⟨x.2.1 i e,(h i e).2⟩,x.2.2)

end WLMI
