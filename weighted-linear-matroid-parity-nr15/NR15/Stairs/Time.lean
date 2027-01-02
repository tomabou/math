import NR15.Stairs.Pitch

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Stairs


open NR53 NR15.Tenure
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n p k i j u v x y s t l r : ℕ}
  {c e : Mem ℕ}

namespace Pitch
variable {h : Pitch}


def Enough (h : Pitch) (c e : Mem ℕ) (i u v : ℕ) :=
  ∀ j, i ≤ j → j ≤ h.d → h.time c j + v ≤ h.time e j + u

def Fits (h : Pitch) (i : ℕ) (r t : ℕ) :=
  r ≤ h.height i ∧ 16*t ≤ h.height i

theorem Enough.refl : Enough h c c i u u := fun _ _ _ => le_rfl

theorem Enough.below (a : Enough h c e i u v) (f : i ≤ j) : Enough h c e j u v :=
  fun l m => a l (f.trans m)

theorem Enough.expand (a : Enough h c e i u v) (k : ℕ) :
    Enough h c e i (u+k) (v+k) := by
  intro j l m
  have := a j l m
  omega

theorem Enough.more {v' : ℕ} (a : Enough h c e i u v) (p : v' ≤ v) :
    Enough h c e i u v' := by
  intro j l m
  have := a j l m
  omega

theorem revise_enough (d : v ≤ h.slice*u) :
    Enough h c (revise h.d i u c) (i+1) 0 v := by
  rintro (_|j) f g
  · omega
  rw [time,time,revised g,ite_eq_right (by omega : ¬j < i),show c j + u + 1 = (c j+1)+u by omega,Nat.mul_add h.slice (c j + 1) u]
  omega

theorem Enough.delay (a : Enough h c e i u (v+t)) (w : u + s ≤ h.time c i)
    (l : i ≤ h.d) : v + (s+t) ≤ h.time e i := by
  have := a i le_rfl l
  omega

theorem Valid.bounds (z : h.Valid) (w : Fresh h.P h.d c) (q : i ≤ h.d)
    (p : t ≤ h.time c i) : Fits h i (h.height i) t :=
  ⟨le_rfl,(Nat.mul_le_mul_left _ p).trans (z.lapse w q)⟩

theorem Valid.free (z : h.Valid) (f : Fresh h.P h.d c) (q : i < h.d) :
    h.height i + 1 + h.time c (i+1) ≤ h.height (i+1) ∧
    2*h.span i + h.time c (i+1) ≤ h.height (i+1) := by
  have hv := z.lapse (i:=i+1) f q
  have hn := z.next i
  unfold span
  omega

theorem Valid.headroom (z : h.Valid) (f : Fresh h.P h.d c) (q : 0 < h.d) :
    h.slice + h.time c 1 ≤ h.height 1 := by
  have g := z.lapse (i:=1) f q
  have k := meter (h:=h) (c:=c) (i:=0)
  change h.slice ≤ h.time c 1 at k
  omega

theorem Valid.up (z : h.Valid) (p : i ≤ j) : h.height i ≤ h.height j := by
  induction p with
  | refl => exact le_rfl
  | @step k p y =>
    have := z.next k
    change h.height i ≤ h.height (k+1)
    exact y.trans (by omega)

end Pitch


end NR15.Stairs
