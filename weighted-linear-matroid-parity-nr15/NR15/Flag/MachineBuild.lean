import NR15.Flag.MachineCycle
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Epoch
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR53.Skew.Hubs
open NR53.Branched NR53.Branched.Rescan.Period Finset
open NR15.Flag.Ordered NR15.Flag.Ordered.Bottom.Pass.Harbor
open NR15.Tier NR15.Tier.Market NR15.Digit NR15.Run NR15.Flag.Numerical
open Vessel Vessel.Win
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {c k : ℕ} {δ : ℝ}
    {d e : Market.Desk F} {K K' : Grid F} {p : Size} {J : Relay.Solver F}
    {a : Change d e}
open NR53.Wedge NR53.Wedge.Recover NR15.Root.Tags Module
open NR15.Flag.Aux.Ridge
variable {ok : NR15.Root.TF.Sound F J} {pos : 0 < δ}
variable {u : Archive ok pos c p d}
namespace DeskPay
open Parameters
open Ordered.Pale
variable {I : Type} {T : I → ℝ} {P : I → Size} {D E : I → Market.Desk F}
    {G H : I → Grid F} {L : I → Labels}
    (g : ∀ i, Fund c (P i) (T i))
    (v : ∀ i, Point c (P i) (D i) (G i))
variable (x : ∀ i, Cycle c (P i) (D i)) (ok : NR15.Root.TF.Sound F J) (pos : 0 < δ)
    {M : I → Ramp.Rack.ListAt}
    {z : ∀ i, Contour ((x i).scene ok pos)} (m : ∀ i, (z i).describes 0 (M i))
include g m

theorem listed (i : I) : PriceList ((x i).scene ok pos).plate (M i) (T i) := by
  intro b
  let e := (x i).scene ok pos
  have h := Flock.Trunk.tally (m i) e.fit b
  have k : Station.Menu.Cloth.width e.K e.R b ≤ total (P i) := by
    cases b
    · exact le_rfl
    exact (g i).rows
  have l := Nat.mul_le_mul_left e.S k
  have y : Flock.lands e.plate.1 b ≤ Station.Menu.Cloth.width e.K e.R b := by
    cases b
    · exact (x i).v.dims
    exact (min_le_right _ _).trans (x i).v.width
  refine (Nat.cast_le.mpr ?_).trans (g i).wide
  change Flock.lands e.plate.1 b + Mix.tally (Ramp.Rack.batch (M i,0,extentCount _) b) ≤ 10000*e.S*total (P i)
  rw [Nat.mul_assoc]
  apply le_trans _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 10000))
  have p := h.trans l
  rw [Nat.add_comm]
  exact (Nat.add_le_add_left (show Flock.lands e.plate.1 b ≤ 4*Station.Menu.Cloth.width e.K e.R b
    by omega) _).trans p

theorem pay_build {A : I → Mem ℕ} {ρ : I → Table F} :
    Paid F (fun i => (rawIn (P i) (D i),M i,A i,ρ i))
      (fun i => build (d:=D i) ((x i).scene ok pos) (M i) (A i) (ρ i)) T := by
  have v := fun i => (x i).v
  let h := fun i => (rawIn (P i) (D i),M i,A i,ρ i)
  have b := budget g
  have u := (Fixed.var (F:=F)).paid h b
  have a := ((u.fst.seq (pay_plate g v)).pair u.snd.fst).seq
    (Win.paid_catalog b (listed g x ok pos m))
  have l := ((u.fst.seq (pay_codes g v)).pair (u.fst.seq (paid_size g v))).seq
    (Dock.paid_locator b (fun i => ((g i).funds (v i)).width))
  have t := u.snd.snd.fst.pair (u.fst.fst.fst.pair l)
  refine (a.pair (t.pair (u.snd.snd.snd.pair u.fst.snd.snd.fst.snd.snd.snd.fst.fst))).seq
    (Dock.paid_collect b ?_)
  intro i
  have j := (m i).good.length
  have k := j true
  have w := j false
  rw [Dock.area,Nat.mul_comm,Nat.cast_mul]
  exact (g i).table_cost k (w.trans (Nat.mul_le_mul_right _
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))))

end DeskPay
end NR15.Flag.Aux.Epoch
