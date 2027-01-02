import NR15.Jetty.Rank

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Jetty

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
open NR15.Root.High NR15.Root.High.Logbook NR15.Cedar NR15.Vote NR15.Radius
open Postorder Postorder.Split Contacts.Remap
variable {F : Type} [Field F] [DecidableEq F] {n m k l o j t a r : ℕ}
  {f g : Replace.Packet F} {i x : Fin n} {e : Fin m ↪ Fin n}
  {R : ℕ → ℕ → Prop} {color : Fin n → Bool} {μ : Fin n → Prop}
  {G : Matrix (Fin n) (Fin n) F}
local notation "P" => Old.area n f
local notation "Q" => Old.area m g
set_option maxHeartbeats 700000
open Branched.Refill
variable {X : Type} [Fintype X] {τ : Reprice.Task X n}
  {H H' : Form F (Fin n → F)} {y z : File F} {vs vs' : Fast.Ranges}
  {bit : ℕ → Bool}
local notation "u₀" => Old.replay τ y H
local notation "u₁" => Old.replay τ z H'
local notation "C" => Logbook.count


structure Gap (f : Replace.Packet F) (color : Fin n → Bool) (μ : Fin n → Prop)
    (r k j o : ℕ) (i : Fin n) : Prop where
  order : k < j
  next : j < o
  good : o < f.1
  first : i ∈ Old.area n f k
  mid : i ∈ Old.area n f j
  last : i ∈ Old.area n f o
  clean : ∀ x ∈ Old.area n f o, ¬ μ x
  long : Logbook.count f i k + r < Logbook.count f i j
  dark : ∃ x ∈ Old.area n f o, color x = true ∧ x ∉ Old.area n f j

theorem Gap.enough (q : Gap f color μ r k j o i) (v : t ≤ r) :
    Gap f color μ t k j o i :=
  {q with long := lt_of_le_of_lt (Nat.add_le_add_left v _) q.long}

variable [NeZero n]

theorem gain (h : RunsTo u₀ color y.count)
    (i : Fin n) (b : k ≤ l) (d : l ≤ y.count) :
    (u₀).tall k i + (C y.tape i l:ℤ) ≤ (u₀).tall l i + (C y.tape i k:ℤ) := by
  induction l with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero b
    exact le_rfl
  | succ l ih =>
    rcases b.eq_or_lt with rfl|p
    · exact le_rfl
    have a := ih (by omega) (by omega)
    rw [Route.tall_next]
    by_cases e : i ∈ Old.area n y.tape l
    · rw [Logbook.succ e, ite_eq_left (show i ∈ (u₀).zone l from e)]
      have t := (h l d).positive
      omega
    rw [Logbook.equal e, ite_eq_right (show i ∉ (u₀).zone l from e)]
    omega


end NR15.Jetty
