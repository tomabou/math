import NR15.Jetty.Steps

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

def Within (f : Replace.Packet F) (U : Set (Fin n)) (b d : ℕ) :=
  ∀ k < d, Old.area n f (b+k) ⊆ U

def Blank (f : Replace.Packet F) (U : Set (Fin n)) (b : ℕ) :=
  ∀ i ∈ U, Logbook.count f i b = 0

structure Pass (f g : Replace.Packet F) (color : Fin n → Bool)
    (μ : Fin n → Prop) (toll : Fin n → ℕ) (G : Matrix (Fin n) (Fin n) F)
    (old fresh : Fin n → ℤ) (U : Set (Fin n)) (b c d d' : ℕ) : Prop where
  left : Within f U b d
  right : Within g U c d'
  keep : ∀ k j o i, b ≤ k → o < b+d →
    Gap f color μ (toll i) k j o i → Land f g G old fresh k

theorem Within.blank (v : Within f U 0 b) (w : Disjoint U V) :
    Blank f V b := by
  intro i u
  by_contra! h
  obtain ⟨k,r,t,_⟩ := Logbook.selected (Nat.pos_of_ne_zero h)
  exact Set.disjoint_left.mp w (v k r (by simpa using t)) u

theorem Within.snoc (h : Within f U 0 b) (w : Within f V b d) :
    Within f (U ∪ V) 0 (b+d) := by
  intro k hk i e
  by_cases s : k < b
  · exact .inl (h k s e)
  apply Or.inr
  apply w (k-b) (by omega)
  rwa [Nat.add_sub_of_le (by omega : b ≤ k), ← Nat.zero_add k]

theorem Pass.empty :
    Pass f g color μ toll G old fresh U 0 0 0 0 :=
  ⟨fun k e => (Nat.not_lt_zero k e).elim,fun k e => (Nat.not_lt_zero k e).elim,
   fun _ _ _ _ _ e => (Nat.not_lt_zero _ e).elim⟩

theorem Pass.snoc (p : Pass f g color μ toll G old fresh U 0 0 b c)
    (s : Pass f g color μ toll G old fresh V b c d d') (w : Disjoint U V) :
    Pass f g color μ toll G old fresh (U ∪ V) 0 0 (b+d) (c+d') := by
  refine ⟨p.left.snoc s.left,p.right.snoc s.right,?_⟩
  intro k j o i h u e
  rw [Nat.zero_add] at u
  by_cases t : b ≤ k
  · exact s.keep k j o i t u e
  apply p.keep k j o i h _ e
  rw [Nat.zero_add]
  by_contra! b₀
  have m : i ∈ U := p.left k (by omega) (by simpa using e.first)
  apply Set.disjoint_left.mp w m
  apply s.left (o-b) (by omega)
  rw [Nat.add_sub_of_le b₀]
  exact e.last


end NR15.Jetty
