import NR15.Flag.Meter

/-! The stationary branch, including the equal-price restart and
the test for actual consumption. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Station
open NR53 NR53.Branched NR53.Substitute.Pool
open Consent Finset Renew
variable {F : Type} [Field F] [DecidableEq F] {δ : ℝ} {I : Type*}
  {T : I → Digit.Stage F} {X : I → Digit.Frame F} {U : I → Ordinary.Answer}
  {H N K B : I → ℕ} {M : I → Bool}

local notation "A" => (fun i => rate δ (H i) (N i) (K i))
local notation "D" => (fun i => logFactor (200*N i))
local notation "R" => (fun i => Digit.Stage.record (T i) (X i))

variable (d : 0 < δ) (q : ∀ i, State (T i) (X i) (N i))
  (z : ∀ i, Shape (T i) (H i) (N i) (B i)) (l : ∀ i, B i ≤ K i)

include d z l

theorem rate_budget : Budget A := fun i => (z i).one d ((z i).solid.trans_le (l i))

theorem paid_active : Paced F R (fun i => active (T i) (X i)) A D := by
  have g := rate_budget d z l
  have y := paid_count T X g (fun i => (z i).rows d ((z i).solid.trans_le (l i)))
  exact (y.thenFixed (show Fixed F (fun x : ℕ => decide (0 < x)) by circuit) g).paced _

include q
theorem paid_restart (a : ∀ i, Allowed (T i) (X i) (U i)) :
    Paced F (fun i => input (T i) (X i) (U i)) (fun i => data (T i) (X i) (U i)) A D :=
  (Renew.run d a (fun i => (z i).rank) (fun i => (z i).span) (fun i => (q i).small)
    (fun i => (z i).wide.trans (Nat.mul_le_mul (l i) (l i)))).mono (fun _ => bill_le d)

variable (a : ∀ i, 0 < ((T i).read (X i)).live.card)
  (c : ∀ i, ((T i).read (X i)).live.card ≤ B i)
  (m : ∀ i, M i = true → H i ≤ K i)
include a c m

theorem paid_pivot :
    Paced F (fun i => ((T i).record (X i),M i))
      (fun i => Digit.bare (pivot d (T i) (X i) (M i))) A D := by
  have y := Paced.input (F:=F) (a:=fun i => ((T i).record (X i),M i)) (T:=A) (Q:=D)
  have x := (y.fst.pair y.fst.snd.fst.fst).pair y.snd
  have w := Oracle.paid_answer d (fun i => (q i).live (a i)) (fun i => (z i).rank)
    (fun i => (z i).span) (fun i => (z i).wide.trans (Nat.mul_le_mul (l i) (l i))) m
    (fun i => (q i).small) (fun i => (c i).trans ((l i).trans (by omega)))
  have g := x.seq (w.mono (U:=A) (fun _ => oracle_le d))
  exact ((y.fst.pair g).seq (paid_restart d q z l (fun i => (q i).pass d (a i) (M i)))).fst


theorem paid_finish :
    Paced F (fun i => ((T i).record (X i),M i))
      (fun i => Digit.bare (finish d (T i) (X i) (M i))) A D := by
  have v := paid_pivot d q z l a c m
  have p := (Prune.paid T (fun i => pivot d (T i) (X i) (M i))).mono
    (U:=A) (fun i => (z i).prune d ((z i).solid.trans_le (l i)))
  exact (Paced.input.fst.fst.pair v).thenPaid p

theorem paid_hit :
    Paced F (fun i => ((T i).record (X i),M i))
      (fun i => hit d (T i) (X i) (M i)) A D := by
  have v := paid_pivot d q z l a c m
  have w := rate_budget d z l
  have x := fun i => (z i).rows d ((z i).solid.trans_le (l i))
  have y := paid_count T (fun i => pivot d (T i) (X i) (M i)) w x
  exact (((Paced.input.fst.fst.pair v).thenPaid y).pair
    (Paced.input.fst.thenPaid (paid_count T X w x))).thenFixed
      (show Fixed F (fun x : ℕ × ℕ => decide (x.1 < x.2)) by circuit) w

end NR15.Flag.Station
