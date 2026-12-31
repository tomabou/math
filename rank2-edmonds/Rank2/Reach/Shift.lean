import Rank2.Reach.Contract
import Rank2.Internal.Shift
import Rank2.Internal.Moments

/-! A two-point identity for an identically zero transfer. This is used
also for the separation lemma, without any differential arguments. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Reach
open Matrix Transfer Pencil Run Polynomial

variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Matrix (Line m) (Line m) K}
  {D : Matrix (Line m) J K} {x y : Fin m → K} {s : Support m} {i j : Fin m}
local notation "T" => Line m
open Internal

def inR (B : Matrix T T K) (D : Matrix T J K) (x : Fin m → K) :=
  moveR B (res B (scales x)) D
def outL (A : Matrix I T K) (B : Matrix T T K) (x : Fin m → K) :=
  moveL B (res B (scales x)) A

theorem scal_zero : scales (0 : Fin m → K) = 0 := by simp [scales]

theorem inR_origin (B : Matrix T T K) (D : Matrix T J K) : inR B D 0 = D := by
  simp [inR,moveR,res,scal_zero]

theorem outL_origin (A : Matrix I T K) (B : Matrix T T K) : outL A B 0 = A := by
  simp [outL,moveL,res,scal_zero]

theorem to_inR (hx : regular B (scales x)) (D : Matrix T J K) :
    scales x * inR B D x = res B (scales x)*D := by
  rw [inR,moveR,Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.add_mul,
    (of_regular hx).left]

theorem from_outL (hx : regular B (scales x)) (A : Matrix I T K) :
    outL A B x * scales x = A * res B (scales x) := by
  rw [outL,moveL,Matrix.add_mul]
  simpa only [Matrix.mul_add,Matrix.mul_assoc] using
    congrArg (A * ·) (of_regular hx).right

theorem difference (hx : regular B (scales x)) (hy : regular B (scales y))
    (A : Matrix I T K) (D : Matrix T J K) :
    outL A B x * (scales y - scales x) * inR B D y =
      A*res B (scales y)*D - A*res B (scales x)*D := by
  rw [Matrix.mul_sub,Matrix.sub_mul,from_outL hx,Matrix.mul_assoc _ (scales y),to_inR hy]
  simp only [outL,inR,moveL,moveR,Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc]
  abel

theorem outL_change (hx : regular B (scales x)) (hy : regular B (scales y))
    (A : Matrix I T K) :
    outL A B y - outL A B x = outL A B x * (scales y - scales x) * inR B B y := by
  rw [difference hx hy,outL,outL,moveL,moveL]
  abel

def vars (m : ℕ) (K : Type) [Field K] := generic (Support.all m) K

theorem generic_zero (s : Support m) :
    displacement s (0 : Fin m → K) = scales (generic s K) := by
  have h : masked s (0 : Fin m → K) = 0 := by ext i; simp [masked]
  simp [displacement,h,scal_zero,Matrix.map_zero]

theorem good (B : Matrix T T K) :
    regular (B.map (liftHom m K)) (scales (vars m K)) := by
  simpa only [vars,generic_zero] using displacement_regular B (Support.all m) 0

def getL (A : Matrix I T K) (p : I) := A.submatrix (fun _ : Unit => p) id
def getR (D : Matrix T J K) (q : J) := D.submatrix id (fun _ : Unit => q)

theorem get_transfer (A : Matrix I T K) (S : Matrix T T K) (D : Matrix T J K)
    (p : I) (q : J) :
    (getL A p * S * getR D q) () () = (A*S*D) p q := by
  simp [getL,getR,Matrix.mul_apply]

theorem Silent.entry (ha : Silent A B D) (p : I) (q : J) :
    Vanishes (getL A p) B (getR D q) (Support.all m) 0 := by
  rw [Vanishes,generic_zero]
  ext ⟨⟩ ⟨⟩
  change (getL (A.map (liftHom m K)) p * res (B.map (liftHom m K)) (scales (vars m K)) * getR (D.map (liftHom m K)) q) () () = 0
  rw [get_transfer]
  exact congrArg (fun X : Matrix I J _ => X p q) ha

theorem Silent.test (ha : Silent A B D) (f : K →+* F) (u : Fin m → F)
    {S : Matrix T T F} (hr : Resolves (B.map f) (scales u) S) :
    A.map f * S * D.map f = 0 := by
  ext p q
  rw [← get_transfer]
  have hh := (ha.entry p q).test f u (by simp [Support.all]) hr
  exact congrArg (fun X : Matrix Unit Unit _ => X () ()) hh

theorem Silent.onPoint (ha : Silent A B D) (hx : regular B (scales x)) :
    A * res B (scales x) * D = 0 :=
  ha.test (RingHom.id K) x (of_regular hx)

theorem Silent.two (ha : Silent A B D) (hx : regular B (scales x))
    (hy : regular B (scales y)) :
    outL A B x * (scales y - scales x) * inR B D y = 0 := by
  rw [difference hx hy,ha.onPoint hx,ha.onPoint hy,sub_zero]

theorem Silent.map (ha : Silent A B D) (f : K →+* F) :
    Silent (A.map f) (B.map f) (D.map f) :=
  ha.test ((liftHom m F).comp f) (vars m F) (of_regular (good (B.map f)))

theorem Silent.site (ha : Silent A B D) (hx : regular B (scales x)) (i : Fin m) (p : I) (q : J) :
    outL A B x p (i,0) * inR B D x (i,0) q + outL A B x p (i,1) * inR B D x (i,1) q = 0 := by
  have hh := (ha.entry p q).shift (le_refl _) (by simp [Supported,Support.all])
    (of_regular hx) 0
  have ht := (hh.single (i:=i) rfl).first
  simpa only [direct,Matrix.mul_apply,Fin.sum_univ_two,Internal.row_apply,Internal.col_apply,getL,getR,outL,
    inR,moveL,moveR,Matrix.add_apply,Matrix.submatrix_apply,id_eq] using ht

end Rank2.Reach
