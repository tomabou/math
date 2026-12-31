import Rank2.Forest.Sight
import Rank2.Forest.Absorbed

/-! A bank of test columns needs to answer requests only on rows
of the specified component. This distinction keeps auxiliary columns
small when their values come from a delayed matrix. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Circuit Space

variable {m p d w h : ℕ} {K I J : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {C : Mid m K} {R : EntryTable m p K}
    {v u : Probe p K} {e : I → Line m} {F : Mid m K}
    {A : Wire} {g : Gauge K} {x : A K} {s : Sight A Y}
    {z : Bank A (Line m) I} {a : Bank A (Line m) Unit} {b : Right m K}
    {B : Support m}

def Restricted (g : Gauge K) (z : Bank A (Line m) I) (x : A K)
    (F : Mid m K) (B : Support m) (e : I → Line m) (d h : ℕ) :=
  ∀ i : Line m, B i.1 = true → ∀ j, Gives g (z i j) x (F i (e j)) d h

theorem Delivers.restrict (hz : Delivers g z x (F.submatrix id e) d h) :
    Restricted g z x F B e d h := fun i _ j => hz i j

theorem Restricted.join {f : J → Line m} {y : Bank A (Line m) J}
    (hz : Restricted g z x F B e d h) (hy : Restricted g y x F B f d h) :
    Restricted g (fun i => Sum.elim (z i) (y i)) x F B (Sum.elim e f) d h := by
  rintro i hi (j|j)
  · exact hz _ hi j
  · exact hy _ hi j

def lookout (B : Support m) (r : Line m) (e : I → Line m)
    (a : Bank A (Line m) Unit) (z : Bank A (Line m) I)
    (t : WithinLine B × I) : Code A Scalar :=
  if B (e t.2).1 then .lit false else ratioCell a z r (coord t.1) t.2

def Look (B : Support m) (r : Line m) (e : I → Line m)
    (b : Right m K) (F : Mid m K) (t : WithinLine B × I) :=
  if B (e t.2).1 then 0 else residual b r F (coord t.1) (e t.2)

theorem Restricted.look {r : Line m}
    (hz : Restricted g z x F B e d h)
    (ha : Delivers g a x b d h) (hr : B r.1 = true) (t : WithinLine B × I) :
    Gives g (lookout B r e a z t) x (Look B r e b F t) (4*d+3) (4*h+7) := by
  unfold lookout Look
  split
  · exact (Gives.zero g x).weaken (by omega) (by omega)
  · rw [residual_apply]
    have hi : B (coord t.1).1 = true := t.1.1.property
    exact (((ha r ()).mul (hz _ hi t.2)).sub
      ((ha (coord t.1) ()).mul (hz _ hr t.2))).weaken (by omega) (by omega)

omit [DecidableEq K] in
theorem look_clear {r : Line m} (he : ∀ t, Look B r e b F t = 0) :
    (cut (Space.block B) (take B (residual b r F))).submatrix id e = 0 := by
  ext ⟨⟨i,j⟩,hi⟩ l
  exact he ((⟨i,hi⟩,j),l)

omit [DecidableEq K] in
theorem look_hit {r : Line m} {t : WithinLine B × I} (he : Look B r e b F t ≠ 0) :
    B (e t.2).1 = false ∧ residual b r F (coord t.1) (e t.2) ≠ 0 := by
  unfold Look at he
  split at he
  · exact (he rfl).elim
  · next h => exact ⟨Bool.eq_false_iff.mpr h,he⟩

end Rank2.Forest
