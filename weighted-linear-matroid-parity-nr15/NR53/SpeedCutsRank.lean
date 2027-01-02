import NR53.SpeedCutsCount
import NR53.BranchZoneExceptions

/-! Transport a monotone control on the original finite set to positions in the computed permutation. Each isolated exception adds at most two cuts. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Alarm.Segments
open Finset Classical Phys.Uncut.Timeline.Track
variable {n i j k d t m : ℕ} {f g : Mem ℤ} {p q : ℤ × ℤ} {E : Finset ℕ} {u : Mem ℕ}

open Heavy.Group
variable {p₀ : Mem ℕ} {v : Fin n → ℕ} {Z : Finset (Fin n)}

theorem rank_bound (h : Permutes n p₀)
    (b : ∀ i, v i ≤ m)
    (l : ∀ i j, p₀ i.val ≤ p₀ j.val → v i ≤ v j)
    (y : ∀ i ∉ Z, passive (change f g (p₀ i.val)))
    (t : ∀ i ∉ Z, ∀ j ∉ Z, v i = v j → change f g (p₀ i.val) = change f g (p₀ j.val)) :
    (cuts n f g).card ≤ m+1+2*Z.card := by
  let w := fun i : Fin n => (⟨p₀ i.val,h.2 _ i.isLt⟩ : Fin n)
  have p : Function.Injective w := fun _ _ e => h.1 (congrArg Fin.val e)
  let e := Equiv.ofBijective w ⟨p,Finite.surjective_of_injective p⟩
  let q := fun i : ℕ => if c : i < n then v (e.symm ⟨i,c⟩) else 0
  let E := Z.image (fun i => p₀ i.val)
  have z (i : Fin n) : q (p₀ i.val) = v i := by
    unfold q
    rw [dite_eq_left (h.2 _ i.isLt)]
    change v (e.symm (e i)) = _
    rw [e.symm_apply_apply]
  have a (j : ℕ) (x : j < n) : ∃ i : Fin n, p₀ i.val = j := by
    obtain ⟨i,c⟩ := e.surjective ⟨j,x⟩
    exact ⟨i,congrArg Fin.val c⟩
  have r (i : Fin n) (g : p₀ i.val ∉ E) : i ∉ Z :=
    fun y => g (mem_image_of_mem (fun t : Fin n => p₀ t.val) y)
  have c : Controlled n f g q m E := by
    constructor
    · intro i j u k
      obtain ⟨d,rfl⟩ := a i (u.trans_lt k)
      obtain ⟨s,rfl⟩ := a j k
      rw [z,z]
      exact l _ _ u
    · intro i k
      obtain ⟨d,rfl⟩ := a i k
      rw [z];exact b _
    · intro i k
      obtain ⟨d,rfl⟩ := a i k
      exact fun p => y d (r d p)
    intro i k j u
    obtain ⟨d,rfl⟩ := a i k
    obtain ⟨s,rfl⟩ := a j u
    rw [z,z]
    exact fun o₁ o₂ => t d (r d o₁) s (r s o₂)
  exact c.bound.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ card_image_le) _)

end NR53.Alarm.Segments
