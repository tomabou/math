import FastLDMI.Window.Batched.Evaluate

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open MM Arms.Dag
noncomputable section
namespace Queue
open Batched (Line)
variable {K V : Type} [Field K] [DecidableEq V] {i j h : V} {r : V → K}
  {l₀ l₁ : List (Line V K)} {v : Axis V} {n k b H N : ℕ} {d : MM.Bank} {ε C : ℝ}
  {Y X A B : Matrix V V K} {c : Bool}

/-! # One-sided and alternating matrix updates

Each logged shear is I + eₕ rᵀ. A one-sided update adds
−X[:,h] rᵀ on the right. For an alternating table the congruence
also subtracts its transpose. Recording supports separately permits
replaying the shears on an arbitrary external input.
-/

structure Slot (V K : Type) where
  hub : V
  zone : Finset V
  row : V → K
  rise : Bool

variable {a p : Slot V K} {l m : List (Slot V K)}

def Slot.legal (a : Slot V K) :=
  a.hub ∈ a.zone ∧ a.row a.hub = 0 ∧ ∀ j, a.row j ≠ 0 → j ∈ a.zone

def Slot.covers (a p : Slot V K) :=
  ∀ i j, i ∈ p.zone → j ∈ p.zone → (i ∈ a.zone ↔ j ∈ a.zone)

def compatible (a p : Slot V K) :=
  a.rise = p.rise → if a.rise then a.covers p else p.covers a

def mass (l : List (Slot V K)) (i : V) :=
  (l.filter fun a => decide (i ∈ a.zone)).length

structure Sound (l : List (Slot V K)) : Prop where
  legal : ∀ a ∈ l, a.legal
  order : l.Pairwise compatible

structure Room (l : List (Slot V K)) (H : ℕ) : Prop extends Sound l where
  top : ∀ i, mass l i ≤ H

theorem mass_cons (a : Slot V K) (l : List (Slot V K)) (i : V) :
    mass (a::l) i = mass l i + if i ∈ a.zone then 1 else 0 := by
  by_cases h : i ∈ a.zone <;> simp [mass,h]

theorem mass_append (l m : List (Slot V K)) (i : V) :
    mass (l++m) i = mass l i + mass m i := by simp [mass]

theorem Room.tail (z : Room (a::l) H) : Room l H := by
  refine ⟨⟨fun p g => z.legal p (List.mem_cons_of_mem _ g),
    (List.pairwise_cons.mp z.order).2⟩,fun i => ?_⟩
  have y := z.top i
  rw [mass_cons] at y; omega

theorem Room.prefix (z : Room (l++m) H) : Room l H := by
  refine ⟨⟨fun p g => z.legal p (List.mem_append_left _ g),
    (List.pairwise_append.mp z.order).1⟩,fun i => ?_⟩
  have y := z.top i
  rw [mass_append] at y; omega

theorem Room.suffix (z : Room (l++m) H) : Room m H := by
  refine ⟨⟨fun p g => z.legal p (List.mem_append_right _ g),
    (List.pairwise_append.mp z.order).2.1⟩,fun i => ?_⟩
  have y := z.top i
  rw [mass_append] at y; omega

theorem Room.append (zl : Room l H) (zm : Room m k)
    (f : ∀ a ∈ l, ∀ p ∈ m, compatible a p) :
    Room (l++m) (H+k) := by
  refine ⟨⟨fun p g => ?_,List.pairwise_append.mpr ⟨zl.order,zm.order,f⟩⟩,fun i => ?_⟩
  · exact (List.mem_append.mp g).elim (zl.legal _) (zm.legal _)
  rw [mass_append]; exact Nat.add_le_add (zl.top _) (zm.top _)

theorem Room.mono (z : Room l H) (u : H ≤ k) : Room l k :=
  ⟨z.toSound,fun i => (z.top _).trans u⟩

end Queue

end
end FastLDMI.Gliding
