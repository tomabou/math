import Rank2.Prime.ParityTerminal
import Rank2.Prime.ParityPad
import Rank2.BaseChange

/-! The parity input, ordinary rank and a cardinality upper bound for
every support. The bound only uses the vanishing constant matrix. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Parity
open Matrix Finset Pencil

variable {n p m r : ℕ} {K L : Type} [Field K] [Field L]
    {a : Data n n m K} {s : Support m} {x : Fin m → K}

def Form (a : Data n n m K) : Prop :=
  base a = 0 ∧ v a = skew (1 : Fin m → K) * (u a)ᵀ

theorem Form.extend_iff (f : K →+* L) :
    Form (Pencil.extend f a) ↔ Form a := by
  have h : skew (1 : Fin m → L) = (skew (1 : Fin m → K)).map f := by
    ext i j : 1
    simp only [skew,cell,Matrix.map_apply,Matrix.of_apply,Pi.one_apply]
    split_ifs <;> simp
  unfold Form
  change (base a).map f = 0 ∧ (v a).map f =
      skew (1 : Fin m → L) * ((u a).map f)ᵀ ↔ _
  rw [h,← Matrix.transpose_map,← Matrix.map_mul,← Matrix.map_zero f (map_zero f)]
  have hi {I J : Type} : Function.Injective
      (fun M : Matrix I J K => M.map f) := by
    intro M N he
    ext i j : 1
    exact f.injective (congrArg (fun C : Matrix I J L => C i j) he)
  exact and_congr hi.eq_iff hi.eq_iff

theorem scales_skew (x : Fin m → K) :
    scales x * skew (1 : Fin m → K) = skew x := by
  ext i j : 1
  rw [scales,Matrix.diagonal_mul]
  simp [skew,cell,mul_ite]

theorem Form.point (h : Form a) (x : Fin m → K) :
    atPoint a (Support.all m) x = u a * skew x * (u a)ᵀ := by
  have he : masked (Support.all m) x = x := by funext i; simp [masked,Support.all]
  rw [atPoint_formula,h.1,h.2,he,zero_add,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (scales x),scales_skew]

theorem Form.alternating (h : Form a) (x : Fin m → K) :
    Alt (atPoint a (Support.all m) x) := by
  rw [h.point]
  simpa using (skew_alt x).congr (u a)ᵀ

theorem indicator (a : Data n p m K) (s : Support m) :
    atPoint a (Support.all m) (switch s) = atPoint a s (switch s) := by
  rw [atPoint_formula,atPoint_formula]
  have he : masked (Support.all m) (switch s : Fin m → K) = masked s (switch s) := by
    funext i
    cases h : s i <;> simp [switch,Support.all,masked,h]
  rw [he]

theorem scales_generic (s : Support m) (K : Type) [Field K] :
    scales (generic s K) = scales (generic s K) * active s := by
  ext i j : 1
  rw [active,Matrix.mul_diagonal]
  by_cases h : i = j
  · subst j
    cases hs : s i.1 <;> simp [scales,switch,generic,hs]
  · simp [h,scales]

theorem support_le {a : Data n p m K} (h : base a = 0) (s : Support m) :
    Pencil.rank a s ≤ 2 * count s := by
  rw [Pencil.rank,fracRank,symbolic_formula,h,Matrix.map_zero _ (map_zero _),zero_add,
    scales_generic,← slots_proj,← Matrix.mul_assoc (scales _),← Matrix.mul_assoc,
    ← slots_card]
  exact (Matrix.rank_mul_le_left ..).trans
    ((Matrix.rank_mul_le_left ..).trans (Matrix.rank_le_card_width _))

theorem independent.attains (h : independent (u a) s) (ha : Form a) :
    numeric a s (switch s) = 2 * count s := by
  rw [numeric,← indicator,ha.point]
  exact h.rank

theorem independent.full (h : independent (u a) s) (ha : Form a) :
    Pencil.rank a s = 2 * count s :=
  le_antisymm (support_le ha.1 s) ((h.attains ha).ge.trans (numeric_le ..))

end Rank2.Parity

