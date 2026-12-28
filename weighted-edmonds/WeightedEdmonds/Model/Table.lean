import WeightedEdmonds.Model.Field
import WeightedEdmonds.Tables.Interpolation

/-!
A storage layout independent of order choices on dynamic finite sets.
Rows are addressed by s labels with a spare symbol and s exponents.
Precision is the innermost array. Every live entry occupies one scalar
handle; redundant addresses have the same semantics as decoded rows.
-/

noncomputable section
namespace Cost.Sparse
open WSlope WSlope.Global

variable {K k : Type} {s d n p : ℕ}

def cube (m : ℕ) : (s : ℕ) → ((Fin s → Fin m) → Val K) → Val K
  | 0, f => f Fin.elim0
  | s+1, f => .vec m fun i => cube m s fun t => f (Fin.cons i t)

abbrev Row (s d n : ℕ) := SparseIndex s d (Fin n)
abbrev Space (s d n p : ℕ) (k : Type) := Global.Sparse p s d (Fin n) k

def decode (r : Fin s → Fin (n+1)) (v : Fin s → Fin (d+1)) : Row s d n := by
  let a : Fin n → Fin (d+1) := fun i =>
    ⟨min d (∑ j, if r j = i.succ then (v j).val else 0),
      Nat.lt_succ_of_le (min_le_left _ _)⟩
  refine ⟨a,?_⟩
  have hs : (supp a).image Fin.succ ⊆ Finset.univ.image r := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    by_contra hn
    have he (j : Fin s) : r j ≠ i.succ :=
      fun h => hn (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,h⟩)
    apply (supp_mem _ _).mp hi
    exact Fin.ext (by simp [a,he])
  have hb := (Finset.card_le_card hs).trans Finset.card_image_le
  rw [Finset.card_image_of_injective _ (Fin.succ_injective _),Finset.card_univ,
    Fintype.card_fin] at hb
  exact hb

def pack (enc : k → Val K) (B : Space s d n p k) : Val K :=
  cube (n+1) s fun r =>
    cube (d+1) s fun v =>
      .vec p fun i => enc (B i (decode r v))

end Cost.Sparse

end

/-! Height of the sparse layout, including all array lengths. -/

noncomputable section
namespace Cost.Sparse

variable {K k : Type} {H : K → ℕ} {s d b n p : ℕ}

theorem height_vec {f : Fin n → Val K} (h : ∀ i, (f i).height H ≤ b) :
    (Val.vec n f).height H ≤ max (nb n) b :=
  max_le_max le_rfl (Finset.sup_le fun i _ => h i)

theorem height_cube {f : (Fin s → Fin n) → Val K} (h : ∀ i, (f i).height H ≤ b) :
    (cube n s f).height H ≤ max (nb n) b := by
  induction s with
  | zero => exact (h _).trans (le_max_right _ _)
  | succ s ih =>
    apply max_le (le_max_left _ _)
    exact Finset.sup_le fun i _ => ih (fun j => h (Fin.cons i j))

def bound (n p d b : ℕ) := max (nb (n+1)) (max (nb (d+1)) (max (nb p) b))

theorem height_pack (enc : k → Val K) (B : Space s d n p k)
    (h : ∀ i a, (enc (B i a)).height H ≤ b) :
    (pack enc B).height H ≤ bound n p d b :=
  height_cube fun r => height_cube fun v => height_vec fun i => h i (decode r v)

end Cost.Sparse

end

/-!
Canonical addresses by rank among active labels, expressible with
bounded sums and comparisons on scalar indices.
-/

noncomputable section
namespace Cost.Sparse
open WSlope WSlope.Global
variable {s d n : ℕ} (a : Row s d n)

def before (j : Fin n) := (supp a.val).filter (· < j)
def index (j : Fin n) := (before a j).card

theorem index_eq (j : Fin n) :
    index a j = ∑ i, if a.val i ≠ 0 ∧ i < j then 1 else 0 := by
  rw [index,before,supp,Finset.filter_filter, Finset.card_filter]

theorem index_lt (j : Fin n) (hj : a.val j ≠ 0) : index a j < s := by
  apply lt_of_lt_of_le _ a.property
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset _ _,?_⟩
  intro h
  exact lt_irrefl j (Finset.mem_filter.mp (h ((supp_mem _ _).mpr hj))).2

theorem index_strict {i j : Fin n} (hi : a.val i ≠ 0) (h : i < j) :
    index a i < index a j := by
  apply Finset.card_lt_card
  constructor
  · intro t ht
    have hh := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨hh.1,lt_trans hh.2 h⟩
  · intro he
    exact lt_irrefl i (Finset.mem_filter.mp (he (Finset.mem_filter.mpr
      ⟨(supp_mem _ _).mpr hi,h⟩))).2

def atSlot (r : Fin s) (j : Fin n) := a.val j ≠ 0 ∧ index a j = r.val

instance (r : Fin s) (j : Fin n) : Decidable (atSlot a r j) := by
  unfold atSlot
  infer_instance

theorem atSlot_unique {r : Fin s} {i j : Fin n} (hi : atSlot a r i) (hj : atSlot a r j) :
    i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((index_strict a hi.1 h).ne (hi.2.trans hj.2.symm))
  · exact h
  · exact False.elim ((index_strict a hj.1 h).ne (hj.2.trans hi.2.symm))

def field (r : Fin s) (v : Fin n → ℕ) := ∑ j, if atSlot a r j then v j else 0

theorem field_at {r : Fin s} {j : Fin n} (hj : atSlot a r j) (v : Fin n → ℕ) :
    field a r v = v j := by
  rw [field,Fintype.sum_eq_single j,if_pos hj]
  intro i hi
  exact if_neg (fun he => hi (atSlot_unique a he hj))

theorem field_le {b : ℕ} (r : Fin s) (v : Fin n → ℕ) (hv : ∀ j, v j ≤ b) :
    field a r v ≤ b := by
  by_cases h : ∃ j, atSlot a r j
  · obtain ⟨j,hj⟩ := h
    rw [field_at a hj]
    exact hv j
  · simp [field,not_exists.mp h]

def labels (r : Fin s) : Fin (n+1) :=
  ⟨field a r (fun j => j.val+1),Nat.lt_succ_of_le (field_le a r _ fun j => j.isLt)⟩

def powers (r : Fin s) : Fin (d+1) :=
  ⟨field a r (fun j => (a.val j).val),
   Nat.lt_succ_of_le (field_le a r _ fun j => Nat.le_of_lt_succ (a.val j).isLt)⟩

theorem labels_eq (r : Fin s) (j : Fin n) :
    labels a r = j.succ ↔ atSlot a r j := by
  constructor
  · intro h
    by_cases he : ∃ i, atSlot a r i
    · obtain ⟨i,hi⟩ := he
      have hl : labels a r = i.succ := Fin.ext (field_at a hi _)
      rw [(Fin.succ_injective _ (hl.symm.trans h)).symm]
      exact hi
    · have hl : labels a r = 0 := Fin.ext (by simp [labels,field,not_exists.mp he])
      exact False.elim (Fin.succ_ne_zero j (h.symm.trans hl))
  · intro h
    exact Fin.ext (field_at a h _)

theorem decode_address : decode (labels a) (powers a) = a := by
  apply Subtype.ext
  funext j
  apply Fin.ext
  change min d (∑ r, if labels a r = j.succ then (powers a r).val else 0) = _
  by_cases h : a.val j = 0
  · simp [labels_eq,atSlot,h]
  · let r : Fin s := ⟨index a j, index_lt a j h⟩
    have hr : atSlot a r j := ⟨h,rfl⟩
    rw [Fintype.sum_eq_single r,if_pos ((labels_eq a _ _).mpr hr)]
    · unfold powers
      dsimp only
      rw [field_at a hr,min_eq_right (Nat.le_of_lt_succ (a.val j).isLt)]
    · intro t ht
      exact if_neg fun he => ht (Fin.ext ((labels_eq _ _ _).mp he).2.symm)

end Cost.Sparse

end

noncomputable section
namespace Cost.Sparse

open WSlope
variable {K k X I σ : Type} {H : K → ℕ} [Field K] [Field k] [Work H k] {d : ℕ} {p b : X → ℕ}

section Fixed
variable [Fintype I]

def static (f : I → Val K) : Val K :=
  .vec (Fintype.card I) fun i => f ((Fintype.equivFin I).symm i)

omit [Field K] in
theorem static_bits {b : ℕ} {f : I → Val K} (h : ∀ i, (f i).height H ≤ b) :
    (static f).height H ≤ max (nb (Fintype.card I)) b :=
  height_vec fun _ => h _

end Fixed

variable [Fintype σ]

def line (H : K → ℕ) [Work H k] {p : ℕ} (V : Table p d (σ → k)) : Val K :=
  .vec p fun i => static fun a : Fin d × σ => Work.repr H (V (i,a.1) a.2)

theorem line_bits {p b : ℕ} {V : Table p d (σ → k)}
    (h : ∀ i a, Work.ht H (V i a) ≤ b) :
    (line H V).height H ≤ max (nb p) (max (nb (Fintype.card (Fin d × σ))) b) :=
  height_vec fun i => static_bits fun a => (Work.cover _).trans (h (i,a.1) a.2)

end Cost.Sparse

end

/-!
For any numerical frame R, even a singular one, the formal response
equals the local slice of det(I + R ∑ xᵢ Aᵢ). Rank factorizations do
not appear in the numerical algorithm.
-/
noncomputable section
namespace WSlope.Param.Init
open WSlope.Global MvPolynomial WScaling.Polynomial

variable {s d n m : ℕ} {k : Type} [Field k] {A : Fin n → Square m k}

theorem leftPencil (M R : Square m k) (A : Fin n → Square m k) :
    pencil M (fun i => R * A i) =
      M.map C + R.map C * pencil 0 A := by
  rw [pencil_eq,pencil_eq]
  simp only [Matrix.map_mul,Matrix.map_zero _ (map_zero _),zero_add,
    Matrix.mul_sum,Matrix.mul_smul]

def leftBlocks (L : Blocks A s d) (R : Square m k) :
    Blocks (fun i => R * A i) s d where
  U := fun e => R * L.U e
  V := L.V
  identity := by
    intro e M
    change pencil M (fun i => R * (A ∘ e) i) = _
    rw [leftPencil,L.identity]
    simp only [Matrix.map_zero _ (map_zero _),zero_add,Matrix.map_mul,Matrix.mul_assoc]

theorem left_slice (L : Blocks A s d) (x : Frame m k) (e : Block s (Fin n)) :
    frameSlice L 1 e x =
      centerPart e (observe s (startTable 1 d 1 (fun i => U x * A i) 0)) := by
  have hz : WScaling.Polynomial.affine 1 (fun i => U x * A i) 0 = 1 := by
    ext i j
    simp [WScaling.Polynomial.affine]
  rw [(leftBlocks L (U x)).slice 1 e 1 0 (by rw [hz,Matrix.det_one]; exact one_ne_zero),
    hz,Matrix.det_one]
  funext b i
  rw [frameSlice,dilateSlice,one_mul,inversePoint,hz]
  simp only [Blocks.params,param_at,rawBlock_mul,leftBlocks,inv_one]
  rw [Matrix.mul_one,Matrix.mul_assoc]

end WSlope.Param.Init

end

/-!
Semantic specification of a staggered numerical sweep and its final
interpolation. Live samples are used at their exact values; a failed
sample may be represented by zero. All labels, including no labels at all,
are allowed.
-/

noncomputable section
namespace WSlope.LocalEval
open Global MvPolynomial

variable {K ι : Type} [Field K] {s d n P : ℕ}

def stage (A : Full P d (Fin n) K) (v : Fin n → K) (r : ℕ) :=
  moved A (cut v r)

theorem stage_zero (A : Full P d (Fin n) K) (v : Fin n → K) :
    stage A v 0 = A := by rw [stage,prefix_zero,moved_zero]

theorem stage_end (A : Full P d (Fin n) K) (v : Fin n → K) :
    stage A v n = moved A v := by rw [stage,prefix_end]

theorem stage_step (A : Full P d (Fin n) K) (v : Fin n → K) (i : Fin n) :
    stage A v (i.val+1) = moved (stage A v i.val) (oneCoord i (v i)) := by
  rw [stage,stage,prefix_succ,moved_compose]

variable [DecidableEq K] [Fintype ι]

def survivors (sys : System s d ι K) (A : Full P d (Fin n) K)
    (v : Fin n → K) (z : Fin (samples n sys) → K) (i : Fin (samples n sys)) :=
  Live sys A (ray v (z i)) n

theorem interpolate {sys : System s d ι K} {A : Full P d (Fin n) K}
    (hc : s < n → Certified sys A) (v : Fin n → K) (z : Fin (samples n sys) → K)
    (hz : Function.Injective z) (b : Fin P) (a : Exponents (Fin n) d)
    (h : Fin (samples n sys) → K)
    (hv : ∀ i, survivors sys A v z i → h i = stage A (ray v (z i)) n b a)
    [DecidablePred (survivors sys A v z)] :
    blend (survivors sys A v z) z h = moved A v b a := by
  obtain ⟨q,hq,hd,hf⟩ := live_guard hc v
  have he (i : Fin (samples n sys)) (hi : survivors sys A v z i) :
      h i = eval (fun _ => z i) (target A v b a) := by
    rw [hv i hi,stage_end,target_eval]
  have hl : q.totalDegree + (target A v b a).totalDegree <
      Fintype.card (Fin (samples n sys)) := by
    rw [Fintype.card_fin]
    exact Nat.lt_succ_of_le (Nat.add_le_add hd (target_degree A v b a))
  rw [blend_with_exceptions (survivors sys A v z) hz hq (fun i => hf (z i)) he hl,target_eval,ray_one]

end WSlope.LocalEval

end
