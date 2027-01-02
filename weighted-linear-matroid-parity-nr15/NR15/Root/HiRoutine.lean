import NR15.Root.HiSwift
import NR15.Root.HiSlipPay

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Glide
open NR15.Flag NR53.Forest NR53.Phys NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F]
  {t : Stage F} {x : Digit.Frame F} {s : Search.Labels} {K W : Grid F} {p : Mouth.Scale}
  {j c b : ℕ} {δ : ℝ} {v : Body F}
open NR15.Flag.Aux
variable {I : Type} {l k : ℕ}

variable (U : I → Signal F c)
local notation "X" => (fun i => Body.code (Signal.v (U i)))
local notation "T" => (fun i => Signal.t (U i))
local notation "M" => (fun i => Signal.x (U i))
local notation "V" => (fun i => Signal.pair (U i))
local notation "P" => (fun i => scale (T i) (M i) (Body.j (Signal.v (U i))))
local notation "B" => (fun i => Epoch.rate δ l (size (T i)))
local notation "Q" => (fun i => Epoch.factor l (total (size (T i))))
variable (d : 0 < δ) (a : 4194304 ≤ c) (z : 5000 ≤ l)


def lift (l : ℕ) := 512*(l+1)
theorem lift_big (l : ℕ) : l ≤ lift l := by unfold lift;omega

def shipment (δ : ℝ) (l b : ℕ) (u : Signal F c) (w : Body F) (m : Courier.Mix F)
    (y : Epoch.Change u.v.d w.d) : Move u.v (Courier.Mix F) :=
  ⟨w,y,m,Epoch.rate δ l (size u.t),answer u.v.x w.x m,fun _ => Epoch.rate δ b (size u.t)⟩

theorem shipment_bill (d : 0 < δ) (u : Signal F c) (w : Body F) (m : Courier.Mix F)
    {y : Epoch.Change u.v.d w.d} (p : Advances u w) (q : Covers y m)
    (k₀ : k+1 ≤ l) (b₀ : b ≤ l) :
    (shipment δ l b u w m y).Bill δ k (lift l) b 0 := by
  refine ⟨(sized _).ample d.le _,fun Z π h =>
    ⟨q.done _ _ _ _ h,(sized _).ample d.le b,?_⟩⟩
  change Epoch.rate δ l (size u.v.t) + Epoch.rate δ b (size u.v.t) +
    Epoch.charge δ b (size u.v.t) y + w.credit δ k ≤ _
  have i := increase_cost (δ:=δ) (k:=k) (v:=u.v) p.stage p.cost
  have j := charge_upper (δ:=δ) (b:=b) u.valid q
  have m := high_price (δ:=δ) u.v.t l (lift l) 512 (lift_big l) (Nat.le_succ _)
  have z := bigger (δ:=δ) u.v.t (k+1) l k₀
  have r := bigger (δ:=δ) u.v.t b l b₀
  rw [allowance,mul_zero,add_zero]
  change _ ≤ u.v.credit δ k + Epoch.rate δ (lift l) (size u.v.t)
  norm_num only [Nat.cast_ofNat] at m
  linarith only [i,j,m,z,r,(sized u.v.t).ample d.le l]

include d a z
set_option maxHeartbeats 680000 in
theorem routine (k₀ : k+1 ≤ l) (b₀ : b ≤ l) (e : ∀ i, quick (T i) (M i) = true) :
    ∃ m : ∀ i, Move (U i).v (Courier.Mix F),
      (∀ i, Advances (U i) (m i).w ∧ (m i).Valid c) ∧
      Performs (fun i => (U i).v) X m δ k (lift l) b (fun _ => 0) := by
  obtain ⟨w,r,p,h⟩ := swift U d a z e
  choose A q using (fun i => (p i).2)
  let V₁ := fun i => (U i).v
  have valid := fun i => (U i).valid
  have y := fun i => (p i).1
  let m := fun i => shipment δ l b (U i) (w i) (r i) (A i)
  refine ⟨m,fun i => ⟨y i,(y i).stage,(y i).clock,(y i).out,(q i).valid⟩,
    fun i => shipment_bill d _ _ _ (y i) (q i) k₀ b₀,?_,?_⟩
  · have g := pay_log (l:=l) V₁ w A r d.le valid q
    exact (h.fst.pair ((g.paced Q).pair h.snd)).cap (fun i => dominant (lift_big _))
  intro J x Z π b
  exact pay_finish (fun i => V₁ (x i)) (fun i => w (x i)) (fun i => A (x i))
    (fun i => r (x i)) d.le (fun i => valid (x i)) Z π b

end Glide
end NR15.Root.High
