import NR15.Tier.StudyWoodbury
import NR15.Tier.WirePay

/-! Only pointers naming a visible port participate in the solve.
A displaced pivot may occur more than once in the directory. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study.Pull
open NR53 NR53.Phys NR53.Skew NR53.Wedge Classical Matrix Finset NR53.Front
open NR53.Phys.Bands NR53.Phys.Bands.Level Wire.Reader
variable {F : Type} [Field F] [DecidableEq F]

abbrev Task (F : Type) := Image F × Mem F
variable (x : Task F)
abbrev n := width x.1.1.2.1
abbrev h := x.1.1.1
abbrev pivot (e : ℕ) := Print.pivot x.1.1 e
abbrev points (i : ℕ) := x.1.2.1 i
abbrev row (i j : ℕ) := exposed x.1.2.1 x.1.2.2.1 i j
abbrev flag (e : ℕ) := pivot x e < n x ∧ points x (pivot x e) = e+1
def col (i e : ℕ) := row x i (pivot x e) - if i = pivot x e then 1 else 0

def W : Fin (n x) → Fin (n x) → F := fun i j => row x i.val j.val
def H : Matrix (Fin (n x)) (Fin (h x)) F := Matrix.of fun i e => col x i.val e.val
def D : Matrix (Fin (h x)) (Fin (n x)) F :=
  Matrix.of fun e i => if flag x e.val ∧ pivot x e.val = i.val then 1 else 0
def trial (i : Fin (n x)) := x.2 i.val

def Valid := ∀ j : Fin (n x), points x j.val ≠ 0 →
  ∃ e < h x, pivot x e = j.val ∧ points x j.val = e+1

theorem decompose (v : Valid x) : Matrix.of (W x) = 1 + H x * D x := by
  ext i j
  rw [Matrix.add_apply,Matrix.one_apply,Matrix.mul_apply,Matrix.of_apply]
  by_cases b : points x j.val = 0
  · have z (e : Fin (h x)) : D x e j = 0 := by
      rw [D,of_apply,ite_eq_right]
      rintro ⟨⟨_,r⟩,u⟩
      rw [u,b] at r
      omega
    simp only [z,mul_zero,sum_const_zero,add_zero,W,row,Wire.Reader.exposed,points] at *
    simp [b,Fin.val_inj]
  obtain ⟨a,l,t,y⟩ := v j b
  let e : Fin (h x) := ⟨a,l⟩
  have u : D x e j = 1 := by
    rw [D,of_apply,ite_eq_left]
    exact ⟨⟨t ▸ j.isLt,(congrArg (points x) t).trans y⟩,t⟩
  rw [sum_eq_single e, u,mul_one]
  · change row x i.val j.val = _ + col x i.val a
    simp only [col,t,Fin.val_inj,add_sub_cancel]
  · intro q _ r
    rw [D,of_apply,ite_eq_right,mul_zero]
    rintro ⟨⟨_,m⟩,u⟩
    rw [u,y] at m
    exact r (Fin.ext (Nat.succ.inj m.symm))
  simp

theorem action (e : Fin (h x)) (y : ℕ → F) :
    D x e ⬝ᵥ (fun i : Fin (n x) => y i.val) = if flag x e.val then y (pivot x e.val) else 0 := by
  by_cases b : flag x e.val
  · let i : Fin (n x) := ⟨_,b.1⟩
    have u : D x e = axis F i := by
      funext j
      simp only [D,of_apply,axis,Pi.single_apply,Fin.ext_iff,i]
      split_ifs <;> first | rfl | grind
    rw [u,axis_dot,ite_eq_left b]
  have u : D x e = 0 := by ext; simp [D,b]
  rw [u,zero_dotProduct,ite_eq_right b]

def sys := rectangle (h x) (h x) (fun e g =>
  (if e = g then 1 else 0) + if flag x e then col x (pivot x e) g else 0)
def rhs := rectangle (h x) 1 (fun e _ => if flag x e then x.2 (pivot x e) else 0)
def sol := (Normalize.run (h x) 1 (sys x) (rhs x)).2
def z := (block (h x) 1 (sol x)).col 0

theorem system : block (h x) (h x) (sys x) = 1 + D x * H x := by
  ext i j
  change sys x i.val j.val = _
  have q := action x i (fun k => col x k j.val)
  simp only [sys,rectangle_in _ i.isLt j.isLt,Fin.val_inj,Matrix.add_apply,Matrix.one_apply,Matrix.mul_apply]
  exact congrArg (_ + ·) q.symm

theorem solution (v : Valid x) (u : Function.Injective (extend (W x) : (Fin (n x) → F) →ₗ[F] _)) :
    (1 + D x * H x) *ᵥ z x = D x *ᵥ trial x := by
  have r := regular_of_columns u
  rw [decompose x v] at r
  have g := small_regular r
  rw [← system] at g ⊢
  refine (Normalize.solve _ _ _ (rhs x) g 0).trans ?_
  funext i
  change rhs x i.val 0 = D x i ⬝ᵥ (fun k : Fin (n x) => x.2 k.val)
  rw [rhs,rectangle_in _ i.isLt (by decide : 0 < 1),action]

def left := rectangle (h x) (h x) (fun _ e => sol x e 0)
def right := rectangle (h x) (n x) (fun e i => col x i e)
def update := Wire.GridOp.prod (h x) (h x) (n x) (left x) (right x)
def external := tab 0 (n x) (fun i => x.2 i - update x 0 i)

theorem material (p : 0 < h x) (i : Fin (n x)) :
    external x i.val = (trial x - H x *ᵥ z x) i := by
  rw [external,tab_in _ _ i.isLt,update,Wire.GridOp.prod_at p]
  refine congrArg (x.2 i.val - ·) (sum_congr rfl ?_)
  intro k _
  rw [left,right,rectangle_in _ p k.isLt,rectangle_in _ k.isLt i.isLt,mul_comm]
  rfl

theorem compute (p : 0 < h x) (v : Valid x)
    (u : Function.Injective (extend (W x) : (Fin (n x) → F) →ₗ[F] _)) :
    Matrix.of (W x) *ᵥ (fun i : Fin (n x) => external x i.val) = trial x := by
  rw [funext (material x p),decompose x v]
  exact woodbury (solution x v u)

end NR15.Tier.Study.Pull
