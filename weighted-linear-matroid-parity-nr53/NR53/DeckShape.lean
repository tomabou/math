import NR53.DeckDirectory
import NR53.RecoveryBox

/-! The selected heavy child supplies a variable on at most one side. Count all original candidates using the uncompressed directory, including those deleted during the witness search. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Finset Substitute
variable {F : Type} [Field F]
namespace Deck
variable {x : Deck} {b : Bool} {i k j u : ℕ}

variable {a c d N H : ℕ}

def flexibleAt (x : Deck) (b : Bool) (i : ℕ) : Prop :=
  i < x.1 ∧ x.row i = b ∧ x.flex i = true

structure Geometry (x : Deck) (a c d N H : ℕ) : Prop where
  count : x.1 ≤ N+2
  picked : ∃ S : Finset ℕ, S.card ≤ 4*(c+1) ∧ ∀ i < x.1, x.take true i = true → i ∈ S
  all : ∀ b : Bool, ∃ S : Finset ℕ, S.card ≤ (if b then a+c else N) ∧
    ∀ i, x.flexibleAt b i → i ∈ S
  light : ∀ b : Bool, ∃ S : Finset ℕ, S.card ≤ (if b then c else d) ∧
    ∀ i, x.flexibleAt b i → x.owner i ≠ H → i ∈ S

theorem Geometry.small (l : Geometry x a c d N H) : x.n true ≤ 4*(c+1) := by
  obtain ⟨S,g,w⟩ := l.picked
  have u := enumerate_spec (x.take true) x.1
  let f := fun j : Fin (x.n true) =>
    (⟨x.atSlot true j.val,w _ (taken j.isLt).1 (u.valid _ j.isLt).2⟩ : ↥S)
  have t : Function.Injective f := fun i j e =>
    Fin.ext (u.inject _ i.isLt _ j.isLt (congrArg Subtype.val e))
  exact le_trans (by simpa using Fintype.card_le_of_injective _ t) g

def Omitted (x : Deck) (b : Bool) (H : ℕ) :=
  ∀ j < x.n b, x.active b j = true → x.owner (x.atSlot b j) ≠ H

theorem Distinct.missing (r : x.Distinct) (H : ℕ) : x.Omitted true H ∨ x.Omitted false H := by
  by_cases t : x.Omitted true H
  · exact Or.inl t
  unfold Omitted at t
  push Not at t
  obtain ⟨i,y,g,s⟩ := t
  right
  intro j d u e
  have p := taken y
  have q := taken d
  have eq := r _ p.1 _ q.1 p.2.1 q.2.1 g u (s.trans e.symm)
  have f := p.2.2.symm.trans ((congrArg x.row eq).trans q.2.2)
  contradiction

theorem row_of_tail (g : x.n b ≤ k) (u : k < x.t b) : x.flexibleAt b (x.pos b k) :=
  ⟨(address_ok u).1,(address_ok u).2,(fits_iff.mp (read_tail g u).2.2).2.1⟩

theorem Geometry.full (l : Geometry x a c d N H) (r : x.Distinct) (b : Bool) :
    x.t b ≤ (if b then a+c else N) + x.n b := by
  obtain ⟨S,h,t⟩ := l.all b
  exact le_trans (r.count (S:=S) (fun _ g u => t _ (row_of_tail g u))) (Nat.add_le_add_right h _)

theorem Geometry.part (l : Geometry x a c d N H) (r : x.Distinct) (e : x.Omitted b H) :
    x.t b ≤ (if b then c else d) + x.n b := by
  obtain ⟨S,h,t⟩ := l.light b
  refine le_trans (r.count (S:=S) ?_) (Nat.add_le_add_right h _)
  intro i g u
  have a := (fits_iff.mp (read_tail g u).2.2).1
  exact t _ (row_of_tail g u) (fun s => e _ (valid u) a ((owner_at u).trans s))

theorem Geometry.sides (l : Geometry x a c d N H) (r : x.Distinct)
    (h : x.n false = x.n true) :
    Sides a c d N (x.pool true F) (x.pool false F) := by
  refine ⟨h,l.small,l.full r true,l.full r false,?_⟩
  exact (r.missing H).imp (fun e => l.part r e) (fun e => l.part r e)

end Deck
end NR53.Recovery
