import NR15.Tier.Private

/-! A semantic rule for one pass and the corresponding union mask. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Trim
open NR53 NR15.Tier.Stream
variable {F I W : Type} [Field F] [DecidableEq F] [Preorder W]
  {n : ℕ} {X : Grid F} {a : Mem ℕ} {z : I → ℕ} {w : Mem ℤ}
  {s : Fin n → W}

def join (n : ℕ) (p r : Mem Bool) := tab false n (fun i => p i || r i)

def Mask (F : Type) [Field F] (v : Fin n → I → F) (s : Fin n → W) (r : Mem Bool) :=
  Tiers F v s ((↑) : ↥(ids n r) → Fin n)

theorem join_range (n : ℕ) (p r : Mem Bool) :
    Set.range (Sum.elim ((↑) : ↥(ids n p) → Fin n) ((↑) : ↥(ids n r) → Fin n)) =
      Set.range ((↑) : ↥(ids n (join n p r)) → Fin n) := by
  ext i
  simp only [Set.mem_range]
  constructor
  · rintro ⟨(x|x),rfl⟩
    · have e := (mem_ids _ _).mp x.property
      exact ⟨⟨x.val,by simp [join,e]⟩,rfl⟩
    · have e := (mem_ids _ _).mp x.property
      exact ⟨⟨x.val,by simp [join,e]⟩,rfl⟩
  · rintro ⟨⟨i,h⟩,rfl⟩
    simp [join] at h
    rcases h with h|h
    · exact ⟨Sum.inl ⟨i,(mem_ids _ _).mpr h⟩,rfl⟩
    · exact ⟨Sum.inr ⟨i,(mem_ids _ _).mpr h⟩,rfl⟩

namespace Separate
variable (h : Separate n X a z)
  (ord : ∀ i j : Fin n, w i.val ≤ w j.val → s i ≤ s j)

include ord in
theorem adjusted (i : Fin n) :
    column X z i - h.project w (column X z i) ∈
      above F (column X z ∘ (Subtype.val : P X a w n → Fin n)) (s ∘ Subtype.val) (s i) := by
  rw [project,LinearMap.sub_apply,LinearMap.id_apply,sub_sub_cancel]
  by_cases r : active X a i.val = true
  · obtain ⟨t,e,p,g⟩ := assigned w i.isLt r
    let j : P X a w n := ⟨⟨pivot X a w n i.val,t⟩,(mem_ids _ _).mpr p⟩
    rw [h.correction_active w i j e]
    exact Submodule.smul_mem _ _
      (mem_above (y := j) (w := s ∘ Subtype.val) F _ (ord _ j.val g))
  · rw [h.correction_inactive w i r]
    exact Submodule.zero_mem _

include h ord in
theorem restore {r : Mem Bool} (g : Mask F (column (reduced X a w n) z) s r) :
    Mask F (column X z) s (join n (picked X a w n) r) := by
  unfold Mask at g
  rw [← h.projection w] at g
  exact (splice (h.project w) (h.kill w) (h.independent w) (h.adjusted ord) g).transfer
    (join_range _ _ _) Subtype.val_injective

end Separate

theorem clear (w : Mem ℤ) (i : Fin n) (p : a i.val ≠ 0) :
    reduced X a w n i.val (a i.val) = 0 := by
  unfold reduced
  split
  next e =>
    obtain ⟨_,q,t,_⟩ := assigned w i.isLt e
    have z := ((active_iff _ _ _).mp (selected t).1).2
    rw [q] at z
    rw [factor,div_mul_cancel₀ _ z,sub_self]
  next e => by_contra g; exact e ((active_iff _ _ _).mpr ⟨p,g⟩)

theorem support {i : Fin n} {k : ℕ} (e : reduced X a w n i.val k ≠ 0) :
    X i.val k ≠ 0 ∨ (a i.val ≠ 0 ∧ ∃ j : Fin n, a j.val = a i.val ∧ X j.val k ≠ 0) := by
  by_cases g : X i.val k = 0
  · right
    unfold reduced at e
    split at e
    next h =>
      obtain ⟨t,q,_,_⟩ := assigned w i.isLt h
      exact ⟨((active_iff _ _ _).mp h).1,⟨_,t⟩,q,fun u => e (by simp [g,u])⟩
    · exact False.elim (e g)
  · exact Or.inl g

end NR15.Tier.Trim
