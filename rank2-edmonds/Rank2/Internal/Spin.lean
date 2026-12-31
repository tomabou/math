import Rank2.Internal.SquareF
import Rank2.Internal.Chart

/-! One rational surface represented by bounded univariate expressions.
A pivot is taken after multiplying the two-by-two denominator by the
old common denominator. Both the updated numerator and denominator
have degree at most three times the former bound plus two. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack
open Surface Transfer

structure Spin (A : Wire) where
  base : PowerF A
  num : Ax 8 → Ax 8 → PowerF A

namespace Spin

variable {A : Wire} {p : Spin A} {F : PowerF A} {n : ℕ} {v : Fin 8}
    {K : Type} [Field K] [DecidableEq K] {M : Surface 8 K} {y : A K} {t : K}

def wall (p : Spin A) (v : Fin 8) (F : PowerF A) : SquareF.Form A := fun i j =>
  .sub (.mul p.base (SquareF.unit A i j)) (.mul F (p.num (vector v i) (vector v j)))

def column (p : Spin A) (v : Fin 8) (F : PowerF A) (i : Fin 2) (j : Ax 8) : PowerF A :=
  let e := SquareF.adj (p.wall v F)
  .add (.mul (e i 0) (p.num (vector v 0) j)) (.mul (e i 1) (p.num (vector v 1) j))

def pivot (p : Spin A) (v : Fin 8) (F : PowerF A) : Spin A :=
  let d := SquareF.det (p.wall v F)
  ⟨.mul d p.base, fun i j =>
    .add (.mul d (p.num i j))
      (.mul F (.add (.mul (p.num i (vector v 0)) (p.column v F 0 j))
        (.mul (p.num i (vector v 1)) (p.column v F 1 j))))⟩

structure Degree (p : Spin A) (n : ℕ) : Prop where
  den : p.base.bound ≤ n
  ent : ∀ i j, (p.num i j).bound ≤ n

theorem Degree.wall (h : Degree p n) (v : Fin 8) (hf : F.bound ≤ 1) :
    SquareF.Deg (p.wall v F) (1+n) :=
  fun i j => max_le (Nat.add_le_add h.den (SquareF.unit_deg A i j) |>.trans (by omega))
    (Nat.add_le_add hf (h.ent _ _))

theorem Degree.column (h : Degree p n) (v : Fin 8) (hf : F.bound ≤ 1)
    (i : Fin 2) (j : Ax 8) : (p.column v F i j).bound ≤ 1+n+n :=
  max_le (Nat.add_le_add ((h.wall v hf).adj i 0) (h.ent _ _))
    (Nat.add_le_add ((h.wall v hf).adj i 1) (h.ent _ _))

theorem Degree.pivot (h : Degree p n) (v : Fin 8) (hf : F.bound ≤ 1) :
    Degree (p.pivot v F) (3*n+2) := by
  have hd := (h.wall v hf).det
  have h₁ : 1+n+(1+n)+n ≤ 3*n+2 := by omega
  refine ⟨(Nat.add_le_add hd h.den).trans h₁, fun i j =>
    max_le ((Nat.add_le_add hd (h.ent _ _)).trans h₁) ?_⟩
  exact (Nat.add_le_add hf (max_le
    (Nat.add_le_add (h.ent _ _) (h.column v hf 0 j))
    (Nat.add_le_add (h.ent _ _) (h.column v hf 1 j)))).trans (by omega)

def border (M : Surface 8 K) (v : Fin 8) (x : K) := 1 - M.pivot v * Site.probe x

omit [DecidableEq K] in
theorem cleared (M : Surface 8 K) (v : Fin 8) (x : K) (h : M.det v x ≠ 0) :
    M.det v x • M.update v x = M.det v x • M +
      x • (M.west v * ((border M v x).adjugate * M.north v)) := by
  have he : M.det v x • (border M v x)⁻¹ = (border M v x).adjugate := by
    rw [Matrix.inv_def,Ring.inverse_eq_inv,smul_smul,
      show (border M v x).det = M.det v x from rfl,mul_inv_cancel₀ h,one_smul]
  have hu : Site.little (M.pivot v) x = x • (border M v x)⁻¹ := by
    rw [Site.little,res,Site.probe,Matrix.smul_mul,Matrix.one_mul]
    rfl
  rw [Surface.update,Surface.offset,smul_add,hu,← he]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc]
  rw [smul_comm (M.det v x) x]

structure Fits (p : Spin A) (y : A K) (t : K) (M : Surface 8 K) : Prop where
  valid : p.base.atValue y t ≠ 0
  entry : ∀ i j, (p.num i j).atValue y t = p.base.atValue y t * M i j

theorem Fits.wall (h : Fits p y t M) (v : Fin 8) (F : PowerF A) :
    SquareF.ev (p.wall v F) y t = p.base.atValue y t • border M v (F.atValue y t) := by
  ext i j
  change (PowerF.sub _ _).atValue _ _ = _
  rw [PowerF.at_sub,PowerF.at_mul,PowerF.at_mul,h.entry,SquareF.ev_cell,SquareF.ev_unit,
    border,Site.probe,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_apply,Matrix.sub_apply,
    Matrix.smul_apply]
  simp only [Surface.pivot,Matrix.submatrix_apply,smul_eq_mul]
  ring

theorem Fits.det (h : Fits p y t M) (v : Fin 8) (F : PowerF A) :
    (SquareF.det (p.wall v F)).atValue y t =
      p.base.atValue y t ^ 2 * M.det v (F.atValue y t) := by
  rw [SquareF.ev_det,h.wall,Matrix.det_smul,Fintype.card_fin]
  rfl

theorem Fits.column (h : Fits p y t M) (v : Fin 8) (F : PowerF A) (i : Fin 2) (j : Ax 8) :
    (p.column v F i j).atValue y t = p.base.atValue y t ^ 2 *
      ((border M v (F.atValue y t)).adjugate * M.north v) i j := by
  have he (D : Mat2 K) (d : K) : (d • D).adjugate = d • D.adjugate := by
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [Matrix.adjugate_fin_two]
  simp only [Spin.column,PowerF.at_add,PowerF.at_mul,h.entry,SquareF.ev_cell,SquareF.ev_adj,
    h.wall,he,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Fin.sum_univ_two,
    Surface.north,Matrix.submatrix_apply,id_eq]
  ring

theorem Fits.ok (h : Fits p y t M) (v : Fin 8) (F : PowerF A) :
    (p.pivot v F).base.atValue y t ≠ 0 ↔ M.det v (F.atValue y t) ≠ 0 := by
  dsimp only [Spin.pivot]
  rw [PowerF.at_mul,h.det,mul_ne_zero_iff,mul_ne_zero_iff]
  exact ⟨fun hh => hh.1.2,fun hh => ⟨⟨pow_ne_zero 2 h.valid,hh⟩,h.valid⟩⟩

theorem Fits.pivot (h : Fits p y t M) (hr : M.det v (F.atValue y t) ≠ 0) :
    Fits (p.pivot v F) y t (M.update v (F.atValue y t)) := by
  refine ⟨(h.ok v F).mpr hr,?_⟩
  intro i j
  have hh := congrFun (congrFun (cleared M v _ hr) i) j
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Fin.sum_univ_two] at hh
  simp only [Spin.pivot,PowerF.at_mul,PowerF.at_add,h.det,h.column,h.entry]
  simp only [Surface.west,Matrix.submatrix_apply,id_eq] at hh
  linear_combination -(p.base.atValue y t)^3 * hh

end Spin
end Rank2.Internal.Sack

