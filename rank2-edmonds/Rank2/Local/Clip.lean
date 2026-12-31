import Rank2.Direct.Cross
import Rank2.Internal.Feedback
import Rank2.Forest.Restrict

/-! Full coordinates with a restricted list of sites. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

abbrev Area (m : ℕ) := Finset (Fin m)

def bit (P : Area m) : Support m := fun i => decide (i ∈ P)
@[simp] theorem bit_true : bit P i = true ↔ i ∈ P := by simp [bit]
@[simp] theorem bit_false : bit P i = false ↔ i ∉ P := by simp [bit]

def proj (P : Area m) (K : Type) [Field K] := mask (bit P) K

def Within (P : Area m) (x : Fin m → K) := ∀ i, x i ≠ 0 → i ∈ P
theorem Within.inside (h : Within P x) : Supported (bit P) x :=
  fun i hi => not_not.mp fun he => bit_false.mp hi (h i he)
theorem Within.mono (h : Within P x) (hP : P ⊆ Q) : Within Q x :=
  fun _i hi => hP (h _ hi)
theorem Within.rank (h : Within P x) : (scales x).rank ≤ 2 * P.card := by
  simpa [Fintype.card_subtype,Finset.filter_mem_eq_inter] using
    rank_scales (bit P) (x:=x) (fun i hi => bit_true.mpr (h _ hi))

theorem chop {Z : Mid m K} (hx : Within P x) (h : Resolves B (scales x) Z) :
    Resolves (proj P K * B) (scales x) Z := by
  have he : scales x * proj P K = scales x := Internal.Cut.mask_scales _ hx.inside
  have hz : Z * proj P K = Z := Internal.Cut.solve_mask h hx.inside
  constructor
  · rw [← Matrix.mul_assoc,he,h.left]
  · rw [← Matrix.mul_assoc,hz,h.right]

theorem jet_on (hx : Within P x) (a : T → K) :
    jet (proj P K * B) x a = jet B x a := by
  funext n
  have he : scales x * proj P K = scales x := Internal.Cut.mask_scales _ hx.inside
  rw [jet,jet,← Matrix.mul_assoc,he]

theorem trail_on (hx : Within P x) (hr : regular B (scales x)) (a : T → K) :
    trail (proj P K * B) x a = trail B x a := by
  have hz : res B (scales x) * proj P K = res B (scales x) :=
    Internal.Cut.solve_mask (of_regular hr) hx.inside
  rw [trail,trail,(chop hx (of_regular hr)).res_eq,vecMul_vecMul,← Matrix.mul_assoc,hz,vecMul_vecMul]

def Clip (B : Mid m K) (D : Matrix T J K) (P : Area m) (a : T → K) :=
  Quiet (proj P K * B) (proj P K * D) a

def rad (P : Area m) (K : Type) [Field K] := generic (bit P) K

theorem rad_within (P : Area m) (K : Type) [Field K] : Within P (rad P K) := by
  intro i hi
  by_contra he
  simp [rad,generic,bit,he] at hi

theorem rad_good (P : Area m) (B : Mid m K) :
    regular (B.map (liftHom m K)) (scales (rad P K)) := by
  simpa only [generic_zero,rad] using displacement_regular B (bit P) 0

theorem clip_iff :
    Clip B D P a ↔
    let f := liftHom m K
    (replicateRow Unit a).map f * res (B.map f) (scales (rad P K)) * D.map f = 0 := by
  have he := Forest.masked_transfer B (replicateRow Unit a) D (bit P) 0
  rw [generic_zero,generic_zero] at he
  exact eq_iff_eq_cancel_right.mpr he

theorem Clip.test (h : Clip B D P a) (f : K →+* F) {z : Fin m → F}
    (hz : Within P z) (hr : regular (B.map f) (scales z)) :
    (replicateRow Unit a).map f * res (B.map f) (scales z) * D.map f = 0 := by
  have hr' := chop hz (of_regular hr)
  have hq : Silent (replicateRow Unit a) (proj P K * B) (proj P K * D) := h
  have hm : (proj P K).map f = proj P F := mask_map _ _
  have he := hq.test f z (S:=res (B.map f) (scales z)) (by rw [Matrix.map_mul,hm]; exact hr')
  have hw : res (B.map f) (scales z) * proj P F = res (B.map f) (scales z) :=
    Internal.Cut.solve_mask (of_regular hr) hz.inside
  rw [Matrix.map_mul,hm,← Matrix.mul_assoc,Matrix.mul_assoc _ (res _ _),hw] at he
  exact he

theorem Clip.mono (h : Clip B D Q a) (hp : P ⊆ Q) : Clip B D P a :=
  clip_iff.mpr (h.test _ ((rad_within P K).mono hp) (rad_good _ _))
end Rank2.Local
