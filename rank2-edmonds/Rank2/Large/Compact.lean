import Rank2.Large.BlockIndex

/-! Extension by zero and restriction of a full-block transfer.
Both directions hold even when the chosen subset is empty. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Transfer Pencil Finset

variable {m : ℕ} {K F I J : Type} [Field K] [Field F] {S : Finset (Fin m)}
    {C X D : Matrix (Line m) (Line m) K}

theorem local_map (S : Finset (Fin m)) (C : Matrix (Line m) (Line m) K) (f : K →+* F) :
    (localM S C).map f = localM S (C.map f) := by
  simp only [localM,Matrix.map_mul,Matrix.transpose_map,axis_map]

theorem Supported.total (h : Supported (coords S) X) :
    X = extendM S (localM S X) := by
  have he : proj K S * X = X := by
    ext i j; rw [proj_mul]
    split
    · rfl
    · exact (h i j (.inl (fun hi => by simp_all))).symm
  have hf : X * proj K S = X := by
    ext i j; rw [mul_proj]
    split
    · rfl
    · exact (h i j (.inr (fun hi => by simp_all))).symm
  rw [localM,extendM,← Matrix.mul_assoc,← Matrix.mul_assoc,
    axis_long,he,Matrix.mul_assoc,axis_long,hf]

theorem compact_triple (S : Finset (Fin m)) (C : Matrix (Line m) (Line m) K)
    (U V : Matrix (Line S.card) (Line S.card) K) :
    extendM S U * C * extendM S V = extendM S (U * localM S C * V) := by
  simp only [extendM,localM,Matrix.mul_assoc]

theorem compact_add (S : Finset (Fin m)) (U V : Matrix (Line S.card) (Line S.card) K) :
    extendM S (U+V) = extendM S U + extendM S V := by
  rw [extendM,Matrix.mul_add,Matrix.add_mul]; rfl

theorem compact_extend {U V : Matrix (Line S.card) (Line S.card) K}
    (h : Resolves (localM S C) U V) :
    Resolves C (extendM S U) (extendM S V) := by
  constructor
  · rw [compact_triple,← compact_add,h.left]
  · rw [compact_triple,← compact_add,h.right]

theorem compact_restrict (hs : Supported (coords S) X) (h : Resolves C X D) :
    Resolves (localM S C) (localM S X) (localM S D) := by
  have hu := (hs.res h).total
  have hx := hs.total
  constructor
  · have he := h.left
    rw [hx,hu,compact_triple,← compact_add] at he
    simpa only [retract] using congrArg (fun M => localM S M) he
  · have he := h.right
    rw [hx,hu,compact_triple,← compact_add] at he
    simpa only [retract] using congrArg (fun M => localM S M) he

def inflate (S : Finset (Fin m)) (x : Fin S.card → K) :=
  Function.extend (number S) x 0

theorem inflate_at (S : Finset (Fin m)) (x : Fin S.card → K) (i : Fin S.card) :
    inflate S x (number S i) = x i := (number S).injective.extend_apply _ _ _

theorem inflate_within (S : Finset (Fin m)) (x : Fin S.card → K) :
    Within S (inflate S x) := by
  intro i hi
  have hs : ¬∃ j, number S j = i := by
    rintro ⟨j,rfl⟩; exact hi (number_mem _ _)
  simp [inflate,Function.extend,hs]

theorem scale_local (S : Finset (Fin m)) (x : Fin m → K) :
    localM S (scales x) = scales (x ∘ number S) := by
  rw [localM_eq]
  ext i j
  by_cases h : i = j
  · subst j; simp [scales,label]
  · simp [scales,h,(label_inj S).ne h]

theorem Within.supported {x : Fin m → K} (h : Within S x) :
    Supported (coords S) (scales x) := by
  intro i j hi
  by_cases he : i = j
  · subst j; simp at hi; simp [scales,h _ hi]
  · simp [scales,he]

theorem scale_extend (S : Finset (Fin m)) (x : Fin S.card → K) :
    extendM S (scales x) = scales (inflate S x) := by
  have he := (inflate_within S x).supported.total
  rw [scale_local, show inflate S x ∘ number S = x from funext (inflate_at S x)] at he
  exact he.symm

theorem restrict_shift {x : Fin m → K} (h : Within S x) (hs : Resolves C (scales x) D) :
    Resolves (localM S C) (scales (x ∘ number S)) (localM S D) := by
  rw [← scale_local]
  exact compact_restrict h.supported hs

theorem extend_shift {x : Fin S.card → K} {U : Matrix (Line S.card) (Line S.card) K}
    (hs : Resolves (localM S C) (scales x) U) :
    Resolves C (scales (inflate S x)) (extendM S U) := by
  rw [← scale_extend]
  exact compact_extend hs

variable {L : Matrix I (Line m) K} {R : Matrix (Line m) J K}

theorem passive_short : Passive L C R S ↔
    Reach.Silent (L*(axis K S)ᵀ) (localM S C) (axis K S*R) := by
  rw [← passive_all]
  constructor
  · intro h F _ f x U _ hu
    rw [local_map] at hu
    have hh := h F f _ _ (inflate_within S x) (extend_shift hu)
    simpa only [extendM,Matrix.map_mul,Matrix.transpose_map,axis_map,Matrix.mul_assoc] using hh
  · intro h F _ f x U hx hu
    have hs := restrict_shift hx hu
    rw [← local_map] at hs
    have hh := h F f _ _ (by simp [Within]) hs
    rw [(hx.supported.res hu).total]
    simpa only [extendM,Matrix.map_mul,Matrix.transpose_map,axis_map,Matrix.mul_assoc] using hh

end Rank2.Large
