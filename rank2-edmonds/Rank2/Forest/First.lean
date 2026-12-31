import Rank2.Forest.Two
import Rank2.Internal.Origin

/-!
# First-order certificates over arbitrary fields

The quotient by the moving coordinate must specialize at the center.
No derivatives in characteristic zero, limits, or formal power series
are needed. An identically zero expression has zero first coefficient.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Pencil

variable {K I J U : Type} [Field K] {m : ℕ} {t : Fin m → K}
    {x y z : FunctionField m K} {a b c d : K}

structure First (t : Fin m → K) (x y : FunctionField m K) (a b : K) : Prop where
  value : At t y a
  quotient : ∃ r, y = liftHom m K a + x*r ∧ At t r b

namespace First

theorem const (t : Fin m → K) (x : FunctionField m K) (a : K) :
    First t x (liftHom m K a) a 0 :=
  ⟨At.const t a,0,by simp,At.zero t⟩

theorem zero (t : Fin m → K) (x : FunctionField m K) : First t x 0 0 0 := by
  simpa using const t x 0

theorem linear (hx : At t x 0) : First t x x 0 1 :=
  ⟨hx,1,by simp,At.one t⟩

theorem test (h : First t x y a b) (hx : x ≠ 0) (hy : y = 0) : b = 0 := by
  obtain ⟨r,he,hr⟩ := h.quotient
  rw [hy,h.value.eq_zero hy,map_zero,zero_add] at he
  exact hr.eq_zero ((mul_eq_zero.mp he.symm).resolve_left hx)

theorem nonzero (h : First t x y a b) (hx : x ≠ 0) (hb : b ≠ 0) : y ≠ 0 :=
  fun hy => hb (h.test hx hy)

theorem add (h : First t x y a b) (k : First t x z c d) :
    First t x (y+z) (a+c) (b+d) := by
  obtain ⟨r,hr,er⟩ := h.quotient
  obtain ⟨s,hs,es⟩ := k.quotient
  exact ⟨h.value.add k.value,r+s,by rw [hr,hs,map_add]; ring,er.add es⟩

theorem sub (h : First t x y a b) (k : First t x z c d) :
    First t x (y-z) (a-c) (b-d) := by
  obtain ⟨r,hr,er⟩ := h.quotient
  obtain ⟨s,hs,es⟩ := k.quotient
  exact ⟨h.value.sub k.value,r-s,by rw [hr,hs,map_sub]; ring,er.sub es⟩

theorem mul (h : First t x y a b) (k : First t x z c d) :
    First t x (y*z) (a*c) (b*c+a*d) := by
  obtain ⟨r,hr,er⟩ := h.quotient
  obtain ⟨s,hs,es⟩ := k.quotient
  refine ⟨h.value.mul k.value,r*z+liftHom m K a*s,?_,
    (er.mul k.value).add ((At.const t a).mul es)⟩
  rw [hr,hs,map_mul]
  ring

theorem sum (S : Finset I) {f : I → FunctionField m K} {u v : I → K}
    (hf : ∀ i ∈ S, First t x (f i) (u i) (v i)) :
    First t x (∑ i ∈ S, f i) (∑ i ∈ S, u i) (∑ i ∈ S, v i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using zero t x
  | insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

end First

def MatrixFirst (t : Fin m → K) (x : FunctionField m K)
    (Y : Matrix I J (FunctionField m K)) (A B : Matrix I J K) : Prop :=
  ∀ i j, First t x (Y i j) (A i j) (B i j)

namespace MatrixFirst
variable {Y Z : Matrix I J (FunctionField m K)} {A B C D : Matrix I J K}

theorem const (t : Fin m → K) (x : FunctionField m K) (M : Matrix I J K) :
    MatrixFirst t x (M.map (liftHom m K)) M 0 :=
  fun i j => First.const t x (M i j)

theorem add (h : MatrixFirst t x Y A B) (k : MatrixFirst t x Z C D) :
    MatrixFirst t x (Y+Z) (A+C) (B+D) := fun i j => (h i j).add (k i j)

theorem mul [Fintype J] (h : MatrixFirst t x Y A B)
    {Z : Matrix J U (FunctionField m K)} {C D : Matrix J U K}
    (k : MatrixFirst t x Z C D) :
    MatrixFirst t x (Y*Z) (A*C) (B*C+A*D) := by
  intro i j
  rw [Matrix.add_apply,Matrix.mul_apply,Matrix.mul_apply,Matrix.mul_apply,
    Matrix.mul_apply,← Finset.sum_add_distrib]
  exact First.sum _ (fun l _ => (h i l).mul (k l j))

theorem on_block {Y : Mid m (FunctionField m K)} {C D : Mid m K}
    (h : MatrixFirst t x Y C D) (i j : Fin m) :
    MatrixFirst t x (block Y i j) (block C i j) (block D i j) :=
  fun u v => h (i,u) (j,v)

theorem on_col {Y : Right m (FunctionField m K)} {b c : Right m K}
    (h : MatrixFirst t x Y b c) (i : Fin m) :
    MatrixFirst t x (col Y i) (col b i) (col c i) := fun u v => h (i,u) v

theorem wedge_eval {Y Z : Vec (FunctionField m K)} {a b c d : Vec K}
    (h : MatrixFirst t x Y a b) (k : MatrixFirst t x Z c d) :
    First t x (wedge Y Z) (wedge a c) (wedge b c + wedge a d) := by
  have e := ((h 0 ()).mul (k 1 ())).sub ((h 1 ()).mul (k 0 ()))
  simp only [wedge_formula]
  convert e using 1
  ring

end MatrixFirst
end Rank2.Forest
