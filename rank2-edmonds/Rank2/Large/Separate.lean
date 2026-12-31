import Rank2.Large.Guide
import Rank2.Large.Compact

/-! Passing from the measured address classes to the rank condition
for the exact local decomposition. This uses the designated *slot*
only. The other slot may have any direction. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Finset Matrix Transfer

variable {m : ℕ} {C U I J K : Type} [Field K] [Fintype I]
  {S D : Finset (Fin m)} {p : Zones (Fin m)} {L : Matrix I (Line m) K}

def slots (L : Matrix I (Line m) K) (x : Fin m) := L.submatrix id (Prod.mk x)

structure Separate (p : Zones (Fin m)) (L : Matrix I (Line m) K) : Prop where
  live : ∀ x ∈ p.active, slots L x ≠ 0
  pair : ∀ x ∈ p.active, ∀ y ∈ p.active, y ∉ p.group x →
    2 ≤ (fromCols (slots L x) (slots L y)).rank

theorem Zones.Ready.separate [Fintype C] [DecidableEq U]
    {l : ℕ} {k : Keys (Fin m) U l} {M : Marking (Fin m) (Line m) C}
    {Y : C × Bool → Matrix U (Line m) K} {F : C × Bool → Finset U}
    (h : p.Ready k M S F Y) (hm : ∀ x ∈ S, (M.tag x).1 = x)
    (hl : ∀ i, ∃ A : Matrix U I K, Y i = A * L) : Separate p L := by
  have he (x) (hx : x ∈ p.active) :
      (slots L x).col (M.tag x).2 = L.col (M.tag x) := by
    change L.col (x,(M.tag x).2) = _
    exact congrArg L.col (Prod.ext (hm x (h.sub hx)).symm rfl)
  constructor
  · intro x hx hz
    exact h.tested.left_nonzero hl hx (by rw [← he _ hx,hz]; rfl)
  · intro x hx y hy hn
    by_contra hu
    let B := fromCols (slots L x) (slots L y)
    let i := (Sum.inl (M.tag x).2 : Fin 2 ⊕ Fin 2)
    let j := (Sum.inr (M.tag y).2 : Fin 2 ⊕ Fin 2)
    have h₁ : B.col i = L.col (M.tag x) := he x hx
    have h₂ : B.col j = L.col (M.tag y) := he y hy
    have hi : B.col i ≠ 0 := by rw [h₁]; exact h.tested.left_nonzero hl hx
    have hj : B.col j ≠ 0 := by rw [h₂]; exact h.tested.left_nonzero hl hy
    obtain ⟨a,ha,hA⟩ := collinear_of_pair B hi hj (by unfold B; omega)
    rw [h₁,h₂] at hA
    exact hn ((h.exact _ hx _).mpr ⟨hy,collinear_via hl ha hA⟩)

def partMask (S D : Finset (Fin m)) : Support S.card :=
  fun i => decide (number S i ∈ D)

theorem axis_mask (S D : Finset (Fin m)) :
    axis K S * proj K D = Reach.mask (partMask S D) K * axis K S := by
  ext i j
  rw [mul_proj,Reach.mask,Matrix.diagonal_mul]
  by_cases he : label S i = j
  · subst j
    by_cases h : number S i.1 ∈ D <;> simp [partMask,label,h]
  · simp [axis,he]

omit [Fintype I] in
theorem Separate.local_live (h : Separate p L) (hs : S ⊆ p.active) :
    Reach.Live (L * (axis K S)ᵀ) := by
  rw [mul_axis]
  exact fun i => h.live _ (hs (number_mem _ i))

theorem Separate.local_apart (h : Separate p L) {a : ℕ}
    (hp : p.Valid a) (hs : S ⊆ p.active) (x : Fin m) :
    Reach.Apart (L * (axis K S)ᵀ) (partMask S (p.group x)) := by
  rw [mul_axis]
  intro i j hi hj
  have h₁ : number S i ∈ p.group x := of_decide_eq_true hi
  have h₂ : number S j ∉ p.group x := of_decide_eq_false hj
  rw [← hp.same _ _ h₁] at h₂
  exact h.pair _ (hs (number_mem _ i)) _ (hs (number_mem _ j)) h₂

variable {A V : Matrix (Line m) (Line m) K} {R : Matrix (Line m) J K} {a : ℕ}

theorem Separate.split (h : Separate p L) (hp : p.Valid a) (hs : S ⊆ p.active)
    (ha : Reach.Structure) (hv : Passive L A R S) (x : Fin m) :
    Passive L A (proj K (p.group x) * R) S := by
  apply passive_short.mpr
  rw [← Matrix.mul_assoc,axis_mask,Matrix.mul_assoc]
  exact ha.split (h.local_live hs) (h.local_apart hp hs x) (passive_short.mp hv)

theorem Separate.cross (h : Separate p L) (hp : p.Valid a) (hs : S ⊆ p.active)
    (ha : Reach.Structure) (hv : Passive L A R S) (x : Fin m)
    {z : Fin m → K} (hz : Within S z) (he : ∀ i ∈ p.group x, z i = 0)
    (hu : Resolves A (Pencil.scales z) V) :
    Passive L A (proj K (p.group x) * A * V * R) S := by
  apply passive_short.mpr
  have hr := restrict_shift hz hu
  have hf := ha.cross (h.local_live hs) (h.local_apart hp hs x)
    (passive_short.mp hv) (x := z ∘ number S)
    (fun i hi => he _ (of_decide_eq_true hi)) hr.regular
  rw [hr.res_eq] at hf
  have hx : axis K S * (proj K (p.group x) * A * V * R) =
      Reach.mask (partMask S (p.group x)) K * localM S A * localM S V * (axis K S * R) := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,axis_mask]
    conv_lhs => rw [(hz.supported.res hu).total]
    simp only [extendM,localM,Matrix.mul_assoc]
  rw [hx]
  exact hf

end Rank2.Large
