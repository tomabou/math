import Rank2.Forest.GridSweep
import Rank2.Forest.PrimalWork

/-!
# Ground-field output of the three-element sweep

The two masks store the coordinates in {0,1,α}. The first is the
actual support. The second distinguishes α from 1. Full recovery uses
an inclusion-minimal support. Quick recovery requires feasibility.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Triple
open Matrix Pencil Transfer Internal Primal Polynomial

variable {K L : Type} [Field K] [Field L] {m n p r : ℕ} {full : Bool}
    {x t : Fin m → K} {α : K} {f : K →+* L}
    {a : Data n p m K} {P : Matrix (Fin p) (Fin n) K} {y : Report n p m}

abbrev Response (n p m : ℕ) := Both (Record n p m) (Mask m)
abbrev Reply (n p m : ℕ) := Report n p m × Support m
abbrev Query (n p m : ℕ) := Both (Data n p m) Scalar
abbrev Program (n p m : ℕ) := Code (Query n p m) (Response n p m)

def decode (α : K) (y : Reply n p m) : Fin m → K :=
  fun i => if y.1.2.1 i then if y.2 i then α else 1 else 0

def Valid (full : Bool) (a : Data n p m K) (α : K) (y : Reply n p m) : Prop :=
  Realization full a y.1 (decode α y)

def Works (full : Bool) (q : Program n p m) (w : ℕ) (R : ℕ[X]) : Prop :=
  (∀ (K : Type) [Field K] [DecidableEq K] (a : Data n p m K) (α : K), Third α →
    let h := q.run (fun _ => 0) (a,α)
    Valid full a α h.val ∧ h.work ≤ w) ∧
  (∀ (a : Data n p m ℚ) (α : ℚ), Third α →
    let h := q.run bits (a,α)
    Valid full a α h.val ∧ h.work ≤ w ∧ h.peak ≤ R.eval (inputLength a + bits α))

def Speed (full : Bool) (ε : ℝ) : Prop :=
  ∃ (D : ℝ) (R : ℕ[X]), 0 < D ∧ ∀ (n p m : ℕ),
    ∃ (q : Program n p m) (w : ℕ),
      Works full q w R ∧ (w:ℝ) ≤ D*((extent n p m:ℝ)^(9/4+ε) +
        (width m:ℝ)^(Assembly.exponent full ε))

theorem Third.map (h : Third α) (f : K →+* L) : Third (f α) := by
  exact ⟨fun e => h.1 (f.injective (e.trans (map_zero _).symm)),
    fun e => h.2 (f.injective (e.trans (map_one _).symm))⟩

theorem Valid.descend {Y : Reply n p m} (h : Valid full (extend f a) (f α) Y) :
    Valid full a α Y := by
  have he : decode (f α) Y = f ∘ decode α Y := by
    funext i
    simp [decode,apply_ite f]
  rw [Valid,he] at h
  obtain ⟨hr,hn,hs,I,J,hI,hJ,hd⟩ := h
  refine ⟨recorded_extend.mp hr,?_,?_,I,J,hI,hJ,?_⟩
  · rw [numeric,at_extend,rank_map] at hn
    exact hn
  · intro i
    simpa using hs i
  · rw [at_extend,Matrix.submatrix_map] at hd
    change (f.mapMatrix ((atPoint a (Support.all m) (decode α Y)).submatrix I J)).det ≠ 0 at hd
    rw [← RingHom.map_det] at hd
    exact fun e => hd (by rw [e,map_zero])

theorem at_shift (a : Data n p m K) (x t : Fin m → K) :
    atPoint a (Support.all m) x = shift (atPoint a (Support.all m) t)
      (u a) (scales (x-t)) (Pencil.v a) := by
  have h (y : Fin m → K) : masked (Support.all m) y = y := by
    funext i; simp [masked,Support.all]
  have he := scales_add t (x-t)
  rw [add_sub_cancel] at he
  rw [shift,atPoint_formula,atPoint_formula,h,h,he,Matrix.mul_add,Matrix.add_mul,add_assoc]

theorem selected [DecidableEq K] (h : Realization full a y t)
    (hp : Elim.Pivot (atPoint a (Support.all m) t) r P)
    (hr : regular (feedback P (u a) (Pencil.v a)) (scales (x-t)))
    (hz : ∀ i, t i = 0 → x i = 0) :
    Selected full a (actual x) x := by
  have he : masked y.2.1 x = x := by
    funext i
    by_cases hs : y.2.1 i = true
    · simp [masked,hs]
    · have ht := not_ne_iff.mp ((h.2.2.1 i).not.mpr hs)
      simp [masked,hs,hz i ht]
  have hs : Kept full a y.2.1 := h.1.2.1
  have hx : numeric a y.2.1 x = Pencil.rank a y.2.1 := by
    apply le_antisymm (numeric_le _ _ _)
    rw [hs.eq,← h.1.1,← h.2.1,numeric,numeric,← at_mask a y.2.1 x,he,at_shift a x t,
      gain hp.exact hp.reflexive (of_regular hr)]
    exact Nat.le_add_right ..
  have hy := selected_of_run hs hx
  rwa [he] at hy

end Rank2.Triple
