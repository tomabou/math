import GMP.Panels.DividePart

namespace GMP.Panels.Subdivision

open Finset Sum Matrix Equiv UMP.Augment

variable {X I C : Type} [DecidableEq X] [DecidableEq I] [Fintype X] [Fintype I]
  {A : Matrix X X Bit} {m : X → X} {b : X → Prop} {s : Finset I} {σ : Perm I}

open UMP.Shell.Chain

variable {R : Type} [DecidableEq R] [Fintype R] {M : Matrix (V I R) (V I R) Bit}
  {U : Finset (V I R)}

structure Graded (L : V I R → ℕ) (k : ℕ) : Prop where
  pair : ∀ i, L (inl i) + L (inr (inl i)) = 2*k+2
  pos : ∀ i, 0 < L (inl i) ∧ 0 < L (inr (inl i))
  root : ∀ z, L (inr (inr z)) = 0

def layer (L : X → ℕ) (j : ℕ) := univ.filter fun x => L x = j

omit [DecidableEq X] in
theorem layer_iff {L : X → ℕ} {j : ℕ} {x : X} : x ∈ layer L j ↔ L x = j := by
  simp only [layer,mem_filter,mem_univ,true_and]

omit [DecidableEq X] in
theorem layer_perm {L : X → ℕ} {j u : ℕ} (f : Perm X)
    (pairs : ∀ x, L x = j ↔ L (f x) = u) :
    (layer L j).card = (layer L u).card := by
  apply card_bij (fun i _ => f i)
  · exact fun i e => layer_iff.mpr ((pairs i).mp (layer_iff.mp e))
  · exact fun _ _ _ _ e => f.injective e
  intro x mx
  refine ⟨f.symm x,layer_iff.mpr ((pairs _).mpr ?_),f.apply_symm_apply _⟩
  rw [f.apply_symm_apply]
  exact layer_iff.mp mx

variable {L : V I R → ℕ} {k j u : ℕ}

theorem by_match (reg : M.det ≠ 0) (grade : ∀ x y, M x y ≠ 0 → L x + L y = 2*k+1)
    (total : j+u = 2*k+1) : (layer L j).card = (layer L u).card := by
  obtain ⟨f,hit⟩ := Residue.term reg
  apply layer_perm f
  intro x
  have := grade _ _ (hit x)
  omega

namespace Graded

variable (G : Graded L k)
include G

omit [DecidableEq I] [DecidableEq R] in
theorem by_mate (lo : 0 < j) (hi : 0 < u) (total : j+u = 2*k+2) :
    (layer L j).card = (layer L u).card := by
  have inv : Function.Involutive (mate (I := I) (R := R)) := by rintro (i|i|r) <;> rfl
  apply layer_perm inv.toPerm
  intro x
  change L x = j ↔ L (mate x) = u
  rcases x with i|(i|r)
  · rw [mate]; have := G.pair i; omega
  · rw [mate]; have := G.pair i; omega
  rw [mate,G.root]
  omega

omit [DecidableEq I] [DecidableEq R] [Fintype I] [Fintype R] in
theorem origin {x : V I R} (zero : L x = 0) : ∃ r, x = inr (inr r) := by
  rcases x with i|(i|r)
  · exact ((G.pos i).1.ne' zero).elim
  · exact ((G.pos i).2.ne' zero).elim
  exact ⟨r,rfl⟩

omit [DecidableEq I] [DecidableEq R] in
theorem roots_card : (layer L 0).card = Fintype.card R := by
  rw [← card_univ]
  symm
  apply card_bij (fun i _ => inr (inr i))
  · exact fun i _ => layer_iff.mpr (G.root i)
  · exact fun _ _ _ _ e => inr.inj (inr.inj e)
  intro x e
  obtain ⟨r,rfl⟩ := G.origin (layer_iff.mp e)
  exact ⟨r,mem_univ _,rfl⟩

theorem same_card (reg : M.det ≠ 0) (grade : ∀ x y, M x y ≠ 0 → L x + L y = 2*k+1)
    (bound : j ≤ 2*k+1) : (layer L j).card = Fintype.card R := by
  induction j with
  | zero => exact G.roots_card
  | succ j ih =>
    let u := 2*k+1-j
    have hi : 0 < u := by unfold u; omega
    rw [G.by_mate (Nat.succ_pos _) hi (by unfold u; omega),
      by_match reg grade (u := j) (by unfold u; omega)]
    exact ih (by omega)

end Graded

end GMP.Panels.Subdivision

