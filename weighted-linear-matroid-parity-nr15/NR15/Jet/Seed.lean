import NR15.Jet.Gate
import NR15.Jet.Memory
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Jet

open NR53 NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart
open NR53.Substitute.Pool NR15.Flag NR15.Tier NR15.Tier.Market NR15.Cedar Finset
open NR15.Root.High NR15.Flag.Aux.Epoch
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Digit.Stage F} {s y : Digit.Frame F} {u : Ordinary.Answer}
  {b m n h k N M D G H Q g j c : ℕ} {o : Root.Output} {grid : Grid F}
open NR15.Pier NR15.Pier.Item NR15.Root.High.Glide
open NR53.Phys.Reader NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR53.Branched.Rescan.Renew NR53.Wedge NR53.Phase
open NR15.Bay NR53.Repair.Actual.Forest NR53.Phys.Uncut
variable {x : Attempt F c} {Y : Type} {a : I → Y} {T : I → ℝ} {E : I → ℕ}
  {X : I → Attempt F c} {A : ∀ i, Return δ k (X i)}

abbrev seed (x : Attempt F c) :=
  (((t₁ x).rows,(t₁ x).pairs),(x.v.j,axis x),Digit.bare (ground x))
abbrev token (x : Attempt F c) :=
  ((wide₁ x,rank₁ x),poi x,alloc x,matrix x)
abbrev piece (x : Attempt F c) :=
  (token x,(mask x,labels x),lead x)

theorem floor_low (x : Attempt F c) : 1 ≤ fund x :=
  (high_pos _).trans ((high_le _).trans ((wide_total _).trans (buffer_N _)))
theorem room_low (x : Attempt F c) : wide₁ x ≤ fund x := by have := (Bay.room x).wide;omega
theorem rows_low (x : Attempt F c) : (t₁ x).rows ≤ fund x := by
  have h := (width_floor (t₁ x)).trans (buffer_N _)
  unfold fund;omega

variable (X : I → Attempt F c)
abbrev time (X : I → Attempt F c) (i : I) := (fund (X i) : ℝ)
theorem allowance : Budget (time X) := fun i => Nat.one_le_cast.mpr (floor_low (X i))

theorem switches :
    Paid F (fun i => seed (X i)) (fun i => mask (X i)) (time X) := by
  have y := Paid.input (a:=fun i => seed (X i)) (F:=F) (T:=time X)
  have e := y.snd.snd.fst.snd.snd
  have a := y.snd.snd.fst.fst
  have s := ((y.fst.snd.pair (y.fst.fst.pair e.fst.fst.fst.fst.fst.fst)).pair
    (e.snd.snd.pair ((y.snd.fst.snd.pair a.snd).pair a)))
  exact s.seq (Branched.paid_bits F _ (allowance X) (fun i => Nat.cast_le.mpr (pairs (X i)))
    (fun i => Nat.cast_le.mpr (rows_low (X i))) (fun i => Nat.cast_le.mpr (room_low (X i))))

theorem roots :
    Paid F (fun i => seed (X i)) (fun i => labels (X i)) (time X) := by
  have y := Paid.input (a:=fun i => seed (X i)) (F:=F) (T:=time X)
  have e := y.snd.snd.fst.snd.snd
  exact (y.fst.pair (e.fst.pair (e.snd.snd.pair y.snd.snd.fst.fst))).seq
    (Middle.paid_roots (b₀:=fun i => (seed (X i)).2.2.1.2.2.1) (allowance X) (fun i => Nat.cast_le.mpr (room_low (X i)))
      (fun i => Nat.cast_le.mpr (pairs (X i))) (fun i => Nat.cast_le.mpr (rows_low (X i)))
      (fun i => poi (X i)) (fun i => reply (X i)))

theorem cut :
    Paid F (fun i => seed (X i)) (fun i => Uncut.thin (field (X i))) (time X) := by
  have y := Paid.input (a:=fun i => seed (X i)) (F:=F) (T:=time X)
  exact (y.snd.snd.fst.snd.snd.fst.pair ((Fixed.num 0).paid _ (allowance X))).thenFixed
    Window.fixed_control (allowance X)


end NR15.Jet
