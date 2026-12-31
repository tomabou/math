import Rank2.RightBasis.Extend

/-! Retain marked rows by a scan of the labels in descending order.
We charge even for a full prefix copy on each insertion. -/
set_option autoImplicit false
namespace Rank2.RightBasis
open Run
variable {m k : ℕ} {u v : Book m} {t : Support u.count}

theorem Book.mem_put (v : Book m) (x i : Fin m) :
    i ∈ Set.range (v.put x).pick ↔ x = i ∨ i ∈ Set.range v.pick := by
  constructor
  · rintro ⟨j,rfl⟩
    change Fin (v.count+1) at j
    cases j using Fin.cases with
    | zero => exact Or.inl (Book.pick_new v x).symm
    | succ j => exact Or.inr ⟨j,(Book.pick_old v x j).symm⟩
  · rintro (rfl|⟨j,rfl⟩)
    · exact ⟨_,Book.pick_new _ _⟩
    · exact ⟨_,Book.pick_old _ _ _⟩

structure Filtered (u : Book m) (t : Support u.count) (k : ℕ) (v : Book m) : Prop where
  size : v.count ≤ k
  order : StrictMono v.pick
  mem : ∀ i, i ∈ Set.range v.pick ↔
    ∃ j : Fin u.count, j.val < k ∧ t j = true ∧ u.pick j.rev = i

namespace Filtered

theorem empty (u : Book m) (t : Support u.count) : Filtered u t 0 (Book.empty m) := by
  refine ⟨le_rfl,fun i => Fin.elim0 i,fun i => ⟨?_,?_⟩⟩
  · rintro ⟨j,_⟩
    exact Fin.elim0 j
  · rintro ⟨j,hj,_⟩
    omega

theorem skipped {j : Fin u.count} (h : Filtered u t j.val v) (hj : t j ≠ true) :
    Filtered u t (j.val+1) v := by
  refine ⟨Nat.le_succ_of_le h.size,h.order,fun i => ?_⟩
  rw [h.mem]
  constructor
  · rintro ⟨l,hl,h₁,h₂⟩
    exact ⟨l,Nat.lt_succ_of_lt hl,h₁,h₂⟩
  · rintro ⟨l,hl,h₁,h₂⟩
    have hn : l.val ≠ j.val := fun he => hj (Fin.ext he ▸ h₁)
    exact ⟨l,by omega,h₁,h₂⟩

theorem taken {j : Fin u.count} (h : Filtered u t j.val v) (hj : t j = true)
    (hu : StrictMono u.pick) : Filtered u t (j.val+1) (v.put (u.pick j.rev)) := by
  refine ⟨Nat.succ_le_succ h.size,?_,fun i => ?_⟩
  · rw [Book.pick_put]
    refine Fin.strictMono_cons.mpr ⟨fun l => ?_,h.order⟩
    obtain ⟨r,hr,_,he⟩ := (h.mem _).mp (Set.mem_range_self l)
    rw [← he]
    exact hu (Fin.rev_lt_rev.mpr hr)
  · rw [Book.mem_put,h.mem]
    constructor
    · rintro (he|⟨l,hl,h₁,h₂⟩)
      · exact ⟨j,Nat.lt_succ_self _,hj,he⟩
      · exact ⟨l,Nat.lt_succ_of_lt hl,h₁,h₂⟩
    · rintro ⟨l,hl,h₁,h₂⟩
      rcases (Nat.le_of_lt_succ hl).eq_or_lt with he|he
      · exact Or.inl (Fin.ext he ▸ h₂)
      · exact Or.inr ⟨l,he,h₁,h₂⟩

theorem card (h : Filtered u t u.count v) (hu : StrictMono u.pick) :
    v.count = (Finset.univ.filter fun j => t j).card := by
  have hi : Function.Injective (fun j : Fin u.count => u.pick j.rev) :=
    hu.injective.comp Fin.rev_injective
  have he : Finset.univ.image v.pick =
      (Finset.univ.filter fun j => t j).image (fun j : Fin u.count => u.pick j.rev) := by
    ext i
    simpa [Set.mem_range] using h.mem i
  simpa only [Finset.card_image_of_injective _ h.order.injective,Finset.card_image_of_injective _ hi,
    Finset.card_fin] using congrArg Finset.card he

end Filtered
end Rank2.RightBasis
