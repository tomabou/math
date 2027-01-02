import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic

/-! Flags of realized columns, ordered by decreasing weight. -/

set_option autoImplicit false
noncomputable section
namespace NR15.Tier
open Set Submodule
variable {F Y J K W M N : Type} [Field F]
  [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]

section Basic
variable [Preorder W] (F)
def above (v : Y → M) (w : Y → W) (d : W) : Submodule F M :=
  span F (v '' {y | d ≤ w y})

structure Tiers (v : Y → M) (w : Y → W) (c : J → Y) : Prop where
  independent : LinearIndependent F (v ∘ c)
  complete : ∀ d, above F (v ∘ c) (w ∘ c) d = above F v w d

variable {F} {v : Y → M} {w : Y → W} {c : J → Y} {y : Y} {d : W}

theorem mem_above (F : Type) [Field F] [Module F M] (v : Y → M) (h : d ≤ w y) :
    v y ∈ above F v w d := subset_span ⟨y, h, rfl⟩

theorem above_le {s : Submodule F M} (h : ∀ y, d ≤ w y → v y ∈ s) :
    above F v w d ≤ s := by
  apply span_le.mpr
  rintro _ ⟨y, hy, rfl⟩
  exact h y hy

theorem antitone_above (F : Type) [Field F] [Module F M] (v : Y → M) (w : Y → W) :
    Antitone (above F v w) :=
  fun _ _ t => above_le fun _ h => mem_above F v (t.trans h)

theorem above_comp_le (F : Type) [Field F] [Module F M] (v : Y → M) (w : Y → W)
    (c : J → Y) (d : W) : above F (v ∘ c) (w ∘ c) d ≤ above F v w d :=
  above_le fun _ h => mem_above F v h

theorem above_map (f : M →ₗ[F] N) (v : Y → M) (w : Y → W) (d : W) :
    (above F v w d).map f = above F (f ∘ v) w d := by
  rw [above, above, map_span, image_image]
  rfl

theorem Tiers.map (H : Tiers F v w c) (f : M →ₗ[F] N) (d : W) :
    above F ((f ∘ v) ∘ c) (w ∘ c) d = above F (f ∘ v) w d := by
  change above F (f ∘ (v ∘ c)) (w ∘ c) d = _
  rw [← above_map, ← above_map, H.complete]

theorem Tiers.expand (H : Tiers F v w c) (h : d ≤ w y) :
    v y ∈ above F (v ∘ c) (w ∘ c) d := by
  rw [H.complete]
  exact mem_above F v h

theorem above_of_rescale (F : Type) [Field F] [Module F M]
    {u v : Y → M} (h : ∀ i, ∃ t : F, t ≠ 0 ∧ u i = t • v i)
    (w : Y → W) (d : W) : above F u w d = above F v w d := by
  apply le_antisymm
  · apply above_le
    intro i hi
    obtain ⟨t, _, ht⟩ := h i
    rw [ht]
    exact smul_mem _ _ (mem_above F _ hi)
  · apply above_le
    intro i hi
    obtain ⟨t, tn, ht⟩ := h i
    have hu := mem_above F u hi
    rw [ht] at hu
    simpa [smul_smul, tn] using smul_mem (above F u w d) t⁻¹ hu

end Basic

section Greedy
variable [LinearOrder K] (F)

def before (v : Y → M) (key : Y → K) (y : Y) : Submodule F M :=
  span F (v '' {x | key x < key y})

def greedy (v : Y → M) (key : Y → K) : Set Y :=
  {y | v y ∉ before F v key y}

variable {F} {v : Y → M} {key : Y → K} {x y : Y}

theorem before_le {s : Submodule F M} (h : ∀ x, key x < key y → v x ∈ s) :
    before F v key y ≤ s := by
  apply span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  exact h i hi

theorem mem_before (F : Type) [Field F] [Module F M] (v : Y → M) (h : key x < key y) :
    v x ∈ before F v key y := subset_span ⟨x, h, rfl⟩

theorem before_map (f : M →ₗ[F] N) (v : Y → M) (key : Y → K) (y : Y) :
    (before F v key y).map f = before F (f ∘ v) key y := by
  rw [before, before, map_span, image_image]
  rfl

theorem greedy_map_subset (f : M →ₗ[F] N) (v : Y → M) (key : Y → K) :
    greedy F (f ∘ v) key ⊆ greedy F v key := by
  intro y hy h
  apply hy
  rw [← before_map]
  exact mem_map_of_mem h

theorem greedy_of_rescale (F : Type) [Field F] [Module F M]
    {u v : Y → M} (h : ∀ i, ∃ t : F, t ≠ 0 ∧ u i = t • v i)
    (key : Y → K) : greedy F u key = greedy F v key := by
  have le : ∀ y, before F u key y ≤ before F v key y := by
    intro y
    apply before_le
    intro i hi
    obtain ⟨t, _, ht⟩ := h i
    rw [ht]
    exact smul_mem _ _ (mem_before F _ hi)
  have ge : ∀ y, before F v key y ≤ before F u key y := by
    intro y
    apply before_le
    intro i hi
    obtain ⟨t, tn, ht⟩ := h i
    have hu := mem_before F u hi
    rw [ht] at hu
    simpa [smul_smul, tn] using smul_mem (before F u key y) t⁻¹ hu
  ext y
  change u y ∉ before F u key y ↔ v y ∉ before F v key y
  obtain ⟨t, tn, ht⟩ := h y
  rw [le_antisymm (le y) (ge y), ht, smul_mem_iff _ tn]

theorem greedy_nonzero (h : y ∈ greedy F v key) : v y ≠ 0 := by
  intro e
  apply h
  rw [e]
  exact zero_mem _

theorem greedy_indep (F : Type) [Field F] [Module F M] [Finite Y]
    (v : Y → M) (hinj : Function.Injective key) :
    LinearIndepOn F v (greedy F v key) := by
  classical
  have aux (s : Finset Y) (hs : (s : Set Y) ⊆ greedy F v key) : LinearIndepOn F v s := by
    induction s using Finset.induction_on_max_value key with
    | empty => simp
    | insert a s ha he ih =>
      rw [Finset.coe_insert] at hs ⊢
      apply (ih (fun i hi => hs (Or.inr hi))).insert
      intro h
      apply hs (Or.inl rfl : a ∈ insert a (s : Set Y))
      apply span_mono (s := v '' (s : Set Y)) _ h
      apply image_mono
      intro i hi
      have lt : key i < key a := (he i hi).lt_of_ne (fun e => ha (hinj e ▸ hi))
      exact lt
  let := Fintype.ofFinite Y
  simpa using aux (greedy F v key).toFinset (by simp)

theorem greedy_complete (F : Type) [Field F] [Module F M] [Finite Y]
    [Preorder W] (v : Y → M) {w : Y → W}
    (hkey : ∀ x y, key x < key y → w y ≤ w x) (d : W) :
    above F (v ∘ ((↑) : greedy F v key → Y)) (w ∘ (↑)) d = above F v w d := by
  classical
  let := Fintype.ofFinite Y
  apply le_antisymm (above_comp_le _ _ _ _ _)
  let U := above F (v ∘ ((↑) : greedy F v key → Y)) (w ∘ (↑)) d
  let s := Finset.univ.filter (fun x => d ≤ w x ∧ v x ∉ U)
  apply above_le
  intro x hx
  change v x ∈ U
  by_contra h
  obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image s key
    ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, h⟩⟩
  obtain ⟨_, hd, hn⟩ := Finset.mem_filter.mp hy
  have g : y ∈ greedy F v key := by
    intro hb
    apply hn
    refine before_le (s := U) ?_ hb
    intro z hz
    by_contra h'
    exact (hmin z (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hd.trans (hkey z y hz), h'⟩)).not_gt hz
  apply hn
  exact mem_above (w := w ∘ ((↑) : greedy F v key → Y)) (y := ⟨y, g⟩) F
    (v ∘ (↑)) hd

theorem greedy_tiers (F : Type) [Field F] [Module F M] [Finite Y]
    [Preorder W] (v : Y → M) {w : Y → W} (hinj : Function.Injective key)
    (hkey : ∀ x y, key x < key y → w y ≤ w x) :
    Tiers F v w ((↑) : greedy F v key → Y) :=
  ⟨greedy_indep F v hinj, greedy_complete F v hkey⟩

end Greedy
end NR15.Tier
