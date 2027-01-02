import NR15.Flag.Fuel

/-! The ordinary stationary call, prior to considering a motion. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Station
open NR53 NR53.Branched NR53.Substitute.Pool NR53.Phys NR53.Phys.Uncut
open Consent Finset Renew
variable {F : Type} [Field F] [DecidableEq F] {δ : ℝ} {I : Type*}
  {t : Digit.Stage F} {s : Digit.Frame F} {h n b k : ℕ}
  {T : I → Digit.Stage F} {X : I → Digit.Frame F} {H N K B : I → ℕ}

section
variable (d : 0 < δ)

theorem big_enough (a : 0 < (t.read s).live.card) :
    b ≤ tickets d t s h b := by
  rw [tickets,ite_eq_left (show Station.active t s = true from decide_eq_true a)]
  exact Nat.le_add_right _ _
end
section

variable {d : 0 < δ}
theorem Waiting.big (q : Waiting d t s n) (e : wide t s = true) :
    h ≤ tickets d t s h b := by
  rw [tickets,ite_eq_left (show Station.active t s = true from decide_eq_true q.active),
    units,q.idle,ite_eq_right (by decide : false ≠ true),ite_eq_left e]
  exact Nat.le_add_left _ _

theorem Waiting.ordinary (q : Waiting d t s n) (e : wide t s ≠ true) :
    block t s h ≤ tickets d t s h b := by
  rw [tickets,ite_eq_left (show Station.active t s = true from decide_eq_true q.active),
    units,q.idle,ite_eq_right (by decide : false ≠ true),ite_eq_right e]
  exact Nat.le_add_left _ _
end

variable (d : 0 < δ)
local notation "K₀" => (fun i => tickets d (T i) (X i) (H i) (B i))
local notation "A" => (fun i => rate δ (H i) (N i) (K₀ i))
local notation "D" => (fun i => logFactor (200*N i))
local notation "R" => (fun i => Digit.Stage.record (T i) (X i))
local notation "P" => (fun i => source (T i) (X i) (H i))

variable (u : ∀ i, Starts (T i) (X i) (H i) (N i) (B i))
include d u

theorem meter : Budget A := fun i => (u i).shape.one d ((u i).tickets_pos d)

theorem paid_test : Paced F P (fun i => active (T i) (X i)) A D := by
  have g := meter d u
  have y := paid_count T X g (fun i => (u i).shape.rows d ((u i).tickets_pos d))
  exact Paced.input.fst.thenPaid
    (y.thenFixed (show Fixed F (fun x : ℕ => decide (0 < x)) by circuit) g)

theorem paid_open : Paced F P (fun i => ((T i).record (X i),false)) A D := by
  have v := Paced.input (F:=F) (a:=P) (T:=A) (Q:=D)
  exact v.fst.pair (v.thenFixed (show Fixed F (fun _ => false) by circuit) (meter d u))

variable (a : ∀ i, 0 < ((T i).read (X i)).live.card)
include a
theorem paid_probe : Paced F P (fun i => hit d (T i) (X i) false) A D :=
  (paid_open d u).seq (paid_hit d (fun i => (u i).trimmed.toState)
    (fun i => (u i).shape) (fun i => big_enough d (a i)) a
    (fun i => (u i).few) (fun _ h => by contradiction))

theorem paid_first : Paced F P (fun i => Digit.bare (finish d (T i) (X i) false)) A D :=
  (paid_open d u).seq (paid_finish d (fun i => (u i).trimmed.toState)
    (fun i => (u i).shape) (fun i => big_enough d (a i)) a
    (fun i => (u i).few) (fun _ h => by contradiction))

end NR15.Flag.Station

