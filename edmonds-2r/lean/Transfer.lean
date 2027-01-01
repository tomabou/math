import Lines

/-! # Transfer data and translation
The common coordinate space is a product of two-dimensional blocks. A
one-dimensional block can also be embedded by padding with a zero channel.
All inverses are used under their indicated regularity hypotheses. -/

open Filter
set_option autoImplicit false
noncomputable section
namespace SymbolicRank

abbrev Space (I F : Type*) := I → V F
variable {I F : Type*} [Field F]

def X (x : I → F) : Module.End F (Space I F) :=
  LinearMap.pi (fun i => x i • LinearMap.proj i)

@[simp] theorem X_apply (x : I → F) (u : Space I F) (i : I) :
    X x u i = x i • u i := rfl

@[simp] theorem X_zero : X (0 : I → F) = 0 := by
  apply LinearMap.ext
  intro u
  funext i
  simp

theorem X_add (x y : I → F) : X (x+y) = X x + X y := by
  apply LinearMap.ext
  intro u
  funext i
  simp [add_smul]

theorem X_smul (t : F) (x : I → F) : X (t • x) = t • X x := by
  apply LinearMap.ext
  intro u
  funext i
  simp [smul_smul]

def ins [DecidableEq I] (i : I) : V F →ₗ[F] Space I F :=
  LinearMap.single F (fun _ => V F) i

def pr (i : I) : Space I F →ₗ[F] V F := LinearMap.proj i

@[simp] theorem ins_apply [DecidableEq I] (i : I) (v : V F) (j : I) :
    ins i v j = if j = i then v else 0 := Pi.single_apply _ _ _

@[simp] theorem pr_apply (i : I) (v : Space I F) : pr i v = v i := rfl

@[ext] structure Net (I F : Type*) [Field F] where
  C : Module.End F (Space I F)
  a : Space I F →ₗ[F] F
  b : Space I F

namespace Net
variable (p : Net I F)

def D (x : I → F) := 1 - X x * p.C
def OK (x : I → F) := IsUnit (p.D x)
def K (x : I → F) := Ring.inverse (p.D x)
def R (x : I → F) := p.K x * X x
def h (x : I → F) := p.a (p.R x p.b)
def move (x : I → F) : Net I F where
  C := p.C * p.K x
  a := p.a ∘ₗ p.K x
  b := p.b + p.C (p.R x p.b)

section Coord
variable [DecidableEq I]

def row (i : I) := p.a ∘ₗ ins i
def block (i j : I) : Block F := pr i ∘ₗ p.C ∘ₗ ins j
def H (i j : I) := p.row i (p.block i j (p.b j))
def Active := (∀ i, p.b i ≠ 0) ∧ (∀ i, p.row i ≠ 0)

theorem row_apply (i : I) (v : V F) : p.row i v = p.a (ins i v) := rfl
theorem block_apply (i j : I) (v : V F) : p.block i j v = p.C (ins j v) i := rfl

end Coord

@[simp] theorem D_zero : p.D 0 = 1 := by simp [D]
@[simp] theorem OK_zero : p.OK 0 := by simp [OK]
@[simp] theorem K_zero : p.K 0 = 1 := by simp [K, Ring.inverse_one]
@[simp] theorem R_zero : p.R 0 = 0 := by simp [R]
@[simp] theorem h_zero : p.h 0 = 0 := by simp [h]
@[simp] theorem move_zero : p.move 0 = p := by
  unfold move
  simp
  rfl

variable {p} {x z : I → F}

theorem DK (hz : p.OK z) : p.D z * p.K z = 1 :=
  Ring.mul_inverse_cancel _ hz
theorem KD (hz : p.OK z) : p.K z * p.D z = 1 :=
  Ring.inverse_mul_cancel _ hz
theorem DR (hz : p.OK z) : p.D z * p.R z = X z := by
  rw [R, ← mul_assoc, DK hz, one_mul]

theorem K_eq (hz : p.OK z) : p.K z = 1 + p.R z * p.C := by
  have e := KD hz
  rw [D, mul_sub, mul_one, ← mul_assoc, ← R] at e
  exact sub_eq_iff_eq_add.mp e

theorem R_solve (hz : p.OK z) (u : Space I F) :
    p.R z u = X z (u + p.C (p.R z u)) := by
  have e := LinearMap.congr_fun (DR hz) u
  rw [D, Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply,
      Module.End.mul_apply] at e
  rw [map_add]
  exact sub_eq_iff_eq_add.mp e

theorem R_unique (hz : p.OK z) {u v : Space I F}
    (hv : v = X z (u + p.C v)) : p.R z u = v := by
  have e : p.D z v = X z u := by
    rw [D, LinearMap.sub_apply, Module.End.one_apply, Module.End.mul_apply]
    rw [map_add] at hv
    exact sub_eq_iff_eq_add.mpr hv
  rw [R, Module.End.mul_apply, ← e, ← Module.End.mul_apply, KD hz]
  rfl

theorem R_more (hz : p.OK z) (u : Space I F) :
    p.R z u = X z u + p.R z (p.C (X z u)) := by
  conv_lhs => rw [R, K_eq hz, add_mul, one_mul, mul_assoc, LinearMap.add_apply]
  rfl

theorem D_move (hz : p.OK z) (x : I → F) :
    (p.move z).D x * p.D z = p.D (z+x) := by
  change (1 - X x * (p.C * p.K z)) * p.D z = _
  rw [sub_mul, one_mul, mul_assoc, mul_assoc, KD hz, mul_one]
  simp only [D, X_add, add_mul]
  abel

theorem OK_move (hz : p.OK z) (x : I → F) :
    (p.move z).OK x ↔ p.OK (z+x) := by
  constructor
  · intro hx
    unfold OK
    rw [← D_move hz]
    exact IsUnit.mul hx hz
  · intro hx
    have g : IsUnit (p.D (z+x) * p.K z) := IsUnit.mul hx (IsUnit.ringInverse hz)
    rwa [← D_move hz, mul_assoc, DK hz, mul_one] at g

theorem K_move (hz : p.OK z) (hx : (p.move z).OK x) :
    p.K (z+x) = p.K z * (p.move z).K x := by
  have h := (OK_move hz x).mp hx
  apply (IsUnit.mul_right_inj h).mp
  rw [DK h, ← D_move hz, mul_assoc, ← mul_assoc (p.D z), DK hz,
      one_mul, DK hx]

theorem R_move (hz : p.OK z) (hx : (p.move z).OK x) (u : Space I F) :
    p.R (z+x) u = p.R z u + p.K z ((p.move z).R x (u + p.C (p.R z u))) := by
  rw [R, K_move hz hx, X_add, Module.End.mul_apply, LinearMap.add_apply, map_add]
  have e : (p.move z).K x (X z u) =
      X z u + (p.move z).R x (p.C (p.R z u)) := by
    rw [K_eq hx, LinearMap.add_apply]
    rfl
  rw [Module.End.mul_apply, Module.End.mul_apply, e, map_add, map_add ((p.move z).R x), add_comm ((p.move z).R x u)]
  simp only [map_add]
  rw [add_assoc]
  rfl

theorem h_move (hz : p.OK z) (hx : (p.move z).OK x) :
    p.h (z+x) = p.h z + (p.move z).h x := by
  rw [h, R_move hz hx, map_add]
  rfl

theorem move_move (hz : p.OK z) (hx : (p.move z).OK x) :
    p.move (z+x) = (p.move z).move x := by
  apply Net.ext
  · simp only [move, K_move hz hx, mul_assoc]
  · rw [move, move, K_move hz hx]
    rfl
  · change p.b + p.C (p.R (z+x) p.b) = _
    rw [R_move hz hx, map_add, ← add_assoc]
    rfl

section Lines
variable [Fintype I] {c : F} {w : I → F}

theorem OK_line (h : p.OK (z+c • w)) :
    (∀ᶠ t : F in cofinite, p.OK (z+t • w)) ∧
    Line c (fun t => p.K (z+t • w)) := by
  have eq (t : F) : p.D (z+t • w) = p.D z + t • (-(X w * p.C)) := by
    simp [D, X_add, X_smul, add_mul]
    abel
  simp only [OK, K, eq] at h ⊢
  exact lineInv _ _ h

theorem R_line (h : p.OK (z+c • w)) : Line c (fun t => p.R (z+t • w)) := by
  simp only [R, X_add, X_smul]
  exact (OK_line h).2.mul ((Line.const _).add (Line.scale RAt.param (Line.const _)))

theorem h_line (ok : p.OK (z+c • w)) : Line c (fun t => p.h (z+t • w)) :=
  Line.map p.a ((R_line ok).apply (Line.const _))

theorem b_line (ok : p.OK (z+c • w)) (i : I) :
    Line c (fun t => (p.move (z+t • w)).b i) :=
  Line.map (pr i) ((Line.const p.b).add (Line.map p.C ((R_line ok).apply (Line.const p.b))))

variable [DecidableEq I]

theorem row_line (ok : p.OK (z+c • w)) (i : I) :
    Line c (fun t => (p.move (z+t • w)).row i) :=
  Line.map ((ins i).lcomp F F) (Line.map (p.a.compRight F) (OK_line ok).2)

theorem H_line (ok : p.OK (z+c • w)) (i j : I) :
    Line c (fun t => (p.move (z+t • w)).H i j) :=
  (row_line ok i).apply (Line.map (pr i) (Line.map p.C
    ((OK_line ok).2.apply (Line.map (ins j) (b_line ok j)))))

end Lines
end Net
end SymbolicRank

