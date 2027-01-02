import NR15.Sponsor.Engine
import NR15.Hike.Loop
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Sponsor

open NR53 NR15.Run NR15.WP NR15.WP.Union Finset
variable {F X Y Z : Type} [Field F] [DecidableEq F]
  {n h i j k m l t u v r s : ℕ} {S H U V : Finset ℕ} {x : X}
  {w p q d f g : Mem ℕ} {e : ℕ → ℕ → ℕ} {a : Mem Bool}
  {b c : Pin}
variable {D : SetUp S H w e n h t a} {C : Cache S H w e n h t p b}
variable {lo hi M : ℕ} {O : Finset ℕ}
variable {R : Probe F X}

def going (x : Panel X) (s : Tour) := decide (s.1 < x.1.2.2)
def launch (x : Panel X) : Tour := (x.1.2.1,blank,clear,x.2.2.2.2 x.1.2.1)
def plan (R : Probe F X) := Hike.runs going (action R) (rangeCost R)
    (fun x => fuel x.1.1) launch
def rate (h u span M : ℕ) := ((3*span + 4*M : ℕ) : ℝ) * (↑(h+u)+1 : ℝ) + 1

theorem paid_plan (R : Probe F X) : Bill F (plan R) :=
  Hike.bill (quick_action R) (by circuit) (by circuit) (by circuit)

theorem March.hike {y z : Tour} (m : March hi (step w (R.edge x) t a h g) y z k) :
    Hike going (action R) (panel n lo hi h t w a x g) y z k := by
  induction m with
  | nil => exact .nil _
  | cons v _ ih => exact .cons (decide_eq_true v) ih

theorem spend (D : SetUp S H w (R.edge x) n h t a) (W : Window S O w g n lo hi)
    (r : load O w ≤ t*(2*M)) :
    ∃ z, plan R (panel n lo hi h t w a x g) z (rate h (R.width x) (hi-lo) M) ∧
      Grant S w (R.edge x) O t z.2.1 M := by
  obtain ⟨q,c,k,u,f,l,y⟩ := D.granted W r
  refine ⟨(hi,q,c,g hi),⟨k,u.hike,decide_eq_false (lt_irrefl hi),f,?_⟩,y⟩
  exact add_le_add_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l)
    (by positivity)) _


end NR15.Sponsor
