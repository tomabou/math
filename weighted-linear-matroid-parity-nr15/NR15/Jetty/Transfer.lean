import NR15.Jetty.Material
import NR15.Tangent.Course
import NR15.Pine.Pure
import NR15.Root.HiWick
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


variable [NeZero n]
open NR53.Repair.Actual.Forest NR15.Pine

theorem previous (q : Coupled n f g k l) (z : Coupled n f g j o)
    (h : k < j) (a : i ∈ P k) (b₀ : i ∈ P j) : l < o := by
  have v := Logbook.inc a h
  rw [q.count i a,z.count i b₀] at v
  exact lt_of_not_ge fun r => v.not_ge (Logbook.mono g i r)

theorem transfer {owner : Fin n → Fin n}
    (shape : Shape n f)
    (w : ∀ k < f.1, Calm μ (Old.area n f k) → ∃ l, Coupled n f g k l)
    (p : Shoal.Stable g f' d owner μ G old fresh) :
    Shoal.Stable f f' d owner μ G old fresh := by
  intro k j o i q
  have a := q.next.trans q.good
  have b₀ := q.order.trans a
  have t₀ : Calm μ (P o) := q.clean
  obtain ⟨l,u⟩ := w k b₀
    (t₀.sub (shape.nested (q.order.trans q.next).le q.good q.first q.last))
  obtain ⟨j',v⟩ := w j a (t₀.sub (shape.nested q.next.le q.good q.mid q.last))
  obtain ⟨o',z⟩ := w o q.good t₀
  have b : Gap g (rowBits n d) μ (Review.tollAt owner μ i) l j' o' i := by
    refine ⟨previous u v q.order q.first q.mid,previous v z q.next q.mid q.last,z.right,
      u.mem.mp q.first,v.mem.mp q.mid,z.mem.mp q.last,z.area ▸ t₀,?_,?_⟩
    · rw [← u.count _ q.first,← v.count _ q.mid]
      exact q.long
    rw [← v.area,← z.area]
    exact q.dark
  obtain ⟨⟨r,x⟩,t⟩ := p _ _ _ _ b
  exact ⟨⟨_,u.trans x⟩,fun i m => t _ (u.mem.mp m)⟩


end NR15.Jetty
