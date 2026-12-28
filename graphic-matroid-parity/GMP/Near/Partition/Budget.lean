import GMP.Near.Partition.Volume

/-!
# Setup price in terms of graph size

The graph cells pay for both jump directories. In particular no
logarithmic factor is charged to the sampling period or to the
number of rows in the input.
-/

namespace GMP.Near.Partition

open GMP.Cluster GMP.Near.Visit GMP.Near.Codec GMP.Near.Route GMP.Near.Archive

def allowance {k : ℕ} (z : Both k) :=
  z.1.1.1.1.1+mass z+Typed.capacity z.y+z.1.1.R+1

def billFactor (f : Bool) (k : ℕ) := 128+stationsFactor k+slotFactor f k

variable {k : ℕ} {z : Both k} {f : Bool}

theorem capacity_eq (x : Frame) :
    Typed.capacity x = x.a.size*(5*37*34*2*128)*(x.D+1) := by
  unfold Typed.capacity
  ac_rfl

theorem pays (x : Frame) : (x.D+1)*x.a.size ≤ Typed.capacity x := by
  rw [capacity_eq,Nat.mul_comm]
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by decide))

theorem StoredBoth.volume (h : StoredBoth f z) :
    Typed.capacity z.y ≤ graphFactor k*unit z*z.1.1.config.D^2 := by
  have high : z.y.D+1 ≤ z.1.1.config.D^2 := by
    change z.y.D+1 ≤ z.y.D^2
    have b := h.built.sound.base
    change 2 ≤ z.y.D at b
    rw [sq]
    have := Nat.mul_le_mul_right z.y.D b
    omega
  rw [capacity_eq]
  exact Nat.mul_le_mul ((Nat.mul_le_mul_right _ h.second_volume).trans_eq
    (by unfold graphFactor; ac_rfl)) high

theorem StoredBoth.jumpCost (h : StoredBoth f z) :
    (z.1.1.config.D+1)*z.x.a.size ≤ Typed.capacity z.y ∧
    (z.1.1.config.D+1)*z.y.a.size ≤ Typed.capacity z.y ∧
    z.y.a.size ≤ Typed.capacity z.y := by
  have le : (z.1.1.config.D+1)*z.y.a.size ≤ Typed.capacity z.y := pays z.y
  exact ⟨(Nat.mul_le_mul_left _ h.wider.le).trans le,le,
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans le⟩

theorem StoredBoth.bill_bound (h : StoredBoth f z) :
    bill f z ≤ billFactor f k*allowance z := by
  have a := mass_le z
  have u := h.jumpCost.1
  have y := h.jumpCost.2.1
  have le := h.jumpCost.2.2
  have occ : z.1.columns < z.y.a.size := h.built.occupied
  have first : z.1.1.config.N = 2*z.1.1.1.1.1+1 := h.bounds.1
  have second : z.1.1.config.K = 4*z.1.1.1.1.1+1 := h.bounds.2.1
  have height : z.1.1.config.H = 8*(Time.width z.1.1.1.1.1+1) := h.height
  have w := Outer.width_le z.1.1.1.1.1
  have upper : mass z ≤ allowance z := by unfold allowance; omega
  have stations := h.stations.trans (Nat.mul_le_mul_left (stationsFactor k) upper)
  have rows := h.slots.trans (Nat.mul_le_mul_left (slotFactor f k) upper)
  have total : allowance z = z.1.1.1.1.1+mass z+Typed.capacity z.y+z.1.1.R+1 := rfl
  unfold bill layersCost primaryCost secondaryCost cost tableCost dirCost
  change (z.1.1.1.1.1+1+(_+(z.1.1.config.D+1)*z.x.a.size)+_+2)+_+1 ≤ _
  conv_rhs => rw [billFactor,Nat.add_mul,Nat.add_mul]
  omega

theorem height_bound (n : ℕ) :
    Typed.height (Rake.rounds n) ≤ 8100*Near.width n := by
  unfold Typed.height Rake.rounds Near.width
  omega

theorem rounds_bound (n : ℕ) : Rake.rounds n+1 ≤ 9*Near.width n := by
  unfold Rake.rounds Near.width
  omega

end GMP.Near.Partition
