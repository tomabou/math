import Rank2.Internal.Whole
import Rank2.Internal.Product
import Rank2.Internal.Read
import Rank2.CompileCore

/-! Evaluation of the complete surface at an arbitrary regular point.
The same semantic height bound will restart after every short move. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Dense
open Transfer Code Surface

abbrev Product (m : ℕ) := MM.Product (Ax m) (Ax m) (Ax m)
abbrev Inverter (m : ℕ) := Elim.Solve (Ax m) (Ax m)
abbrev Input (m : ℕ) := Both (Face m) (Point m)

variable {m : ℕ} {K : Type} [Field K] [DecidableEq K]
    {A : Wire} {g : Gauge K} {h w t H G N : ℕ} {x : A K}
    {B S : Mid m K} {a : Left m K} {b : Right m K}
    {u : Fin m → K} {M : Surface m K}
    {f : Product m} {q : Inverter m}

def invert (q : Inverter m) (p : Code A (Face m)) := (p.seq q).seq .snd

theorem invert_ok {p : Code A (Face m)}
    (hp : Cost g p x M w h) (hq : Elim.Gauss q t (4*N) G)
    (hi : Fintype.card (Ax m) ≤ N) (hu : IsUnit M) :
    Cost g (invert q p) x (M⁻¹ : Surface m K) (w+t) (solveH N G h) := by
  obtain ⟨r,P,hr,_,he⟩ := solve_expr hp.expr hq hi
  have e : P = M⁻¹ := by
    have hdet := (Matrix.isUnit_iff_isUnit_det M).mp hu
    have hh := congrArg (fun D => M⁻¹ * D * M⁻¹) hr.exact
    simp only [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hdet,Matrix.one_mul] at hh
    rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hdet,Matrix.mul_one] at hh
    exact hh
  rw [e] at he
  exact ⟨he.1,he.2⟩

def unit (m : ℕ) : Code (Input m) (Face m) :=
  .matrix fun i j => .lit (decide (i=j))

def shift (m : ℕ) : Code (Input m) (Face m) :=
  .matrix fun i j => if i = j then
    match i with
    | none => .lit false
    | some p => .atIdx .snd p.1
    else .lit false

def area (m w : ℕ) := Code.matCost (m*2+1) (m*2+1) w

theorem area_eq (m w : ℕ) :
    Code.matCost (Fintype.card (Ax m)) (Fintype.card (Ax m)) w = area m w := by
  rw [Read.ax_card]; rfl

theorem unit_ok (g : Gauge K) (M : Surface m K) (u : Fin m → K) :
    Cost g (unit m) (M,u) (1 : Surface m K) (area m 1) 2 := by
  rw [← area_eq]
  apply Cost.matrix
  intro i j
  rw [Matrix.one_apply]
  simpa [decide_eq_true_eq] using Cost.lit (A := Input m) g ((M,u) : Input m K) (decide (i=j))

theorem shift_ok (M : Surface m K) (hu : Stage.Bounded g h u) (h₂ : 2 ≤ h) :
    Cost g (shift m) (M,u) (diagonal u) (area m 2) h := by
  rw [← area_eq]
  have hz : Cost g (.lit false : Code (Input m) Scalar) (M,u) 0 2 h :=
    (Cost.lit (A := Input m) g ((M,u) : Input m K) false).weaken (by decide : 1 ≤ 2) h₂
  have hp : Cost g (.snd : Code (Input m) (Point m)) (M,u) u 0 h :=
    Cost.snd (g := g) (h := h) (A := Face m) (B := Point m) (y := u) M hu
  apply Cost.matrix
  intro i j
  rw [diagonal,Matrix.diagonal_apply]
  by_cases e : i = j
  · subst j
    rw [ite_eq_left rfl,ite_eq_left rfl]
    cases i with
    | none => exact hz
    | some p => exact hp.get p.1
  · rw [ite_eq_right e,ite_eq_right e]; exact hz

def divider (f : Product m) : Code (Input m) (Face m) :=
  Code.call Code.minusM (unit m) (Code.call f .fst (shift m))

def full (f : Product m) (q : Inverter m) : Code (Input m) (Face m) :=
  Code.call Cost.plusM .fst (Code.call f
    (Code.call f .fst (Code.call f (shift m) (invert q (divider f)))) .fst)

def divW (m w : ℕ) := area m 1 + (area m 2+w) + area m 9
def divH (N H h : ℕ) := 2 + prodH N H h h + 3
def fullW (m w t : ℕ) := area m 2 + (divW m w+t) + w + w + w + area m 9
def fullH (N H G h : ℕ) :=
  let p := prodH N H h (solveH N G (divH N H h))
  h + prodH N H (prodH N H h p) h + 3

theorem divider_ok (hf : MM.Valid f w H) (hi : Fintype.card (Ax m) ≤ N)
    (hm : Small g h M) (hu : Stage.Bounded g h u) (h₂ : 2 ≤ h) :
    Cost g (divider f) (M,u) ((1:Surface m K)-M*diagonal u) (divW m w) (divH N H h) := by
  have hM : Cost g (.fst : Code (Input m) (Face m)) (M,u) M 0 h := Cost.fst (g := g) (h := h) (B := Face m) (D := Point m) (y := M) hm u
  have he := (unit_ok g M u).matSub (hM.matMul (shift_ok M hu h₂) hf hi hi hi)
  rw [Nat.zero_add,Cost.plusW,area_eq] at he
  exact he

theorem full_ok (hf : MM.Valid f w H) (hq : Elim.Gauss q t (4*N) G)
    (hi : Fintype.card (Ax m) ≤ N)
    (hm : Small g h M) (hu : Stage.Bounded g h u) (h₂ : 2 ≤ h)
    (hr : regular M (diagonal u)) :
    Cost g (full f q) (M,u) (M + M*res M (diagonal u)*M) (fullW m w t) (fullH N H G h) := by
  have hM : Cost g (.fst : Code (Input m) (Face m)) (M,u) M 0 h := Cost.fst (g := g) (h := h) (B := Face m) (D := Point m) (y := M) hm u
  have hd := invert_ok (divider_ok hf hi hm hu h₂) hq hi hr
  have hs := (shift_ok M hu h₂).matMul hd hf hi hi hi
  have he := hM.matAdd ((hM.matMul hs hf hi hi hi).matMul hM hf hi hi hi)
  simp only [Nat.zero_add,Nat.add_zero,Cost.plusW,area_eq] at he
  exact he

end Rank2.Internal.Dense
