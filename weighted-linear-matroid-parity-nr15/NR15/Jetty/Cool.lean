import NR15.Jetty.Pass
import NR53.TieLabPieceCopy
import NR15.Tangent.Course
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

variable {b c d d' : ℕ} {old fresh : Fin n → ℤ}
  {U V : Set (Fin n)} {toll : Fin n → ℕ}
  {f' g' : Replace.Packet F} {y' : Fin m}
open NR15.Tangent NR15.Wade


open NR53.Repair.Actual.Forest

theorem coolPass [NeZero n] (copy : Copies n f b g c d) (room : b+d ≤ f.1)
    (u : Within f U b d) (s : Blank f U b) (t₀ : Blank g U c)
    (same : ∀ i ∈ U, old i = fresh i) (unit : ∀ i ∈ U, G i = (1 : Matrix _ _ F) i) :
    Pass f g color μ toll G old fresh U b c d d := by
  have eq (k) (h : k < d) : P (b+k) = Old.area n g (c+k) :=
    Set.ext fun i => ((copy k h).area i).symm
  have rank (i : Fin n) (m : i ∈ U) (k) (h : k ≤ d) :
      C f i (b+k) = C g i (c+k) := by
    induction k with
    | zero => exact (s i m).trans (t₀ i m).symm
    | succ k ih =>
      rw [← Nat.add_assoc,← Nat.add_assoc]
      by_cases r : i ∈ P (b+k)
      · rw [Logbook.succ r, Logbook.succ (show i ∈ Old.area n g (c+k) by rwa [← eq k h]),
          ih (by omega)]
      rw [Logbook.equal r, Logbook.equal (show i ∉ Old.area n g (c+k) by rwa [← eq k h]),
        ih (by omega)]
  refine ⟨u,fun k h => by rw [← eq k h];exact u k h,?_⟩
  intro k j o i h₀ g₀ q
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h₀
  have a := q.order.trans (q.next.trans g₀)
  have h := Nat.lt_of_add_lt_add_left a
  have p := copy k h
  have v := a.trans_le room
  refine ⟨⟨c+k,v,p.bound,eq k h,fun i m => rank i (u k h m) k h.le,?_⟩,?_⟩
  · intro i _
    have q₀ : g.2.2 (c+k) i.val = f.2.2 (b+k) i.val :=
      (rectangle_in g.2.2 p.bound i.isLt).symm.trans
        ((congrFun p.row i).trans (rectangle_in f.2.2 v i.isLt))
    simp only [item,q₀,p.time,p.pin]
  exact fun i m => ⟨same i (u k h m),fun j => congrFun (unit i (u k h m)) j⟩


end NR15.Jetty
