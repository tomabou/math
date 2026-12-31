import Rank2.OnlineMeso.Plans
import Rank2.OnlineSchedule.Dimensions
import Rank2.Meso.Band

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineMeso
open Online Internal Meso Polynomial PivotLocal OnlinePivot
variable {m d k L c a b : ℕ} {A B : Wire}
variable {n p i j l w u t v h z N C R b' D₀ Q G W T : ℕ} {K : Type}
  {q r : Stage d n p m} {P H : ℕ[X]} {ε α β γ δ D X Y : ℝ}
variable {U : UniformMM.Config} {F : Phase d n p m}


structure Counter (j : ℕ → ℕ) where
  get : ℕ → Run ℕ
  valid : ∀ m, (get m).val = j m ∧ (get m).work ≤ listCost 32 (width m) ∧ (get m).peak = 0
  positive : ∀ m, 0 < j m

def two : Counter (fun _ => 2) where
  get _ := Run.step 2 4
  valid m := ⟨rfl,by
    change 4 ≤ listCost 32 _
    unfold listCost
    have hh : 2 ≤ limit (width m) := by unfold limit;omega
    have := Nat.le_mul_of_pos_right (512*limit (width m)) (show 0 < width m+1 by omega)
    omega,rfl⟩
  positive _ := by decide

def finishSteps : Counter (Stage.slack (49/100) 1) where
  get m := OnlineSchedule.sizeAt (width m) 49
  valid := by
    intro m
    have h := OnlineSchedule.size_ok (x:=49/100) (n:=width m) (a:=49)
      (by unfold width;omega) (by decide) (by norm_num)
    refine ⟨by rw [Stage.slack,one_mul];exact h.1,h.2.1.trans ?_,h.2.2⟩
    unfold listCost
    have := Nat.le_mul_of_pos_right (512*limit (width m)) (show 0 < width m+1 by omega)
    omega
  positive m := by
    rw [Stage.slack,one_mul]
    exact Forest.Stripe.side_pos (by unfold width;omega) _

def endpoints (low high m : ℕ) : Run (ℕ × ℕ × ℕ) :=
  let y := OnlineSchedule.sizeAt (width m) low
  let z := OnlineSchedule.sizeAt (width m) high
  let b := Run.step (y.val,z.val) (y.work+z.work+256)
  let t := OnlineFast.schedule 2 (width m)
  .step (t.val.1,b.val) (b.work+t.work+32)

theorem endpoints_ok (v : OnlineSchedule.Pair α γ) (m : ℕ) :
    (endpoints v.row v.col m).val = (Meso.depth m,MM.side (width m) α,MM.side (width m) γ) ∧
    (endpoints v.row v.col m).work ≤ listCost 32 (width m) ∧ (endpoints v.row v.col m).peak = 0 := by
  have h := OnlineSchedule.sizes_ok v m
  have ht : (OnlineFast.schedule 2 (width m)).val.1 = Meso.depth m :=
    OnlineFast.depth_eq (by decide) (by unfold width;omega)
  have hw : (OnlineFast.schedule 2 (width m)).work =
      16*(OnlineFast.schedule 2 (width m)).val.1 + 8 :=
    OnlineSchedule.climb_exact (width m) (width m) 1
  unfold OnlineSchedule.sizes at h
  simp only [endpoints,Run.step,hw,ht]
  simp only [Run.step] at h
  refine ⟨Prod.ext rfl h.1,?_,trivial⟩
  have hu := h.2.1
  unfold listCost
  have hh : 2 ≤ limit (width m) := by unfold limit;omega
  have := Nat.le_mul_of_pos_right (512*limit (width m)) (show 0 < width m+1 by omega)
  unfold Meso.depth
  unfold limit at *
  omega

def highPair : OnlineSchedule.Pair (17/25) (18/25) :=
  ⟨68,72,by decide,by decide,by norm_num,by norm_num⟩

def mediumPair : OnlineSchedule.Pair (49/100) (17/25) :=
  ⟨49,68,by decide,by decide,by norm_num,by norm_num⟩

end Rank2.OnlineMeso
