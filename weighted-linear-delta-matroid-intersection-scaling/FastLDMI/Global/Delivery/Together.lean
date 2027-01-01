import FastLDMI.Global.Delivery.Stage

/-! # An uninterrupted copy follows the same order in the entire interval -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Delivery
open Finder Finder.Heavy Finder.Inventory Finder.Pressure Shear Pulse
noncomputable section

variable {V W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype W] [DecidableEq W]
    {C D U : Finset V} {i j k : V} {u : W}
    {A B E : Matrix V W K} {q r : V → ℤ} {v : Axis V} {w : Axis W}
    {T : MM.Seed} {β γ M R m n a d e L : ℕ} {b : Bool}
    {x y : V → K} {p : ℤ}
variable {s t : Stage V K} {l r₀ z : Pack V K}
    {P Q : List (Shot V W K)} {S : Finset ℕ} {δ : Heavy.Band V K}

def Adjacent (s t : Stage V K) : Prop :=
  (∀ i, i ∉ s.keys → i ∉ t.keys → (i ∈ s.active ↔ i ∈ t.active)) ∧
  ∀ b i j, s.span i → s.span j → t.span i → t.span j →
    (s.order b i ≤ s.order b j ↔ t.order b i ≤ t.order b j)

def shifts (l : Pack V K) := l.flatMap Stage.keys

def avoids (l : Pack V K) (i : V) := i ∉ shifts l

def uniform (l : Pack V K) (i : V) := ∀ s ∈ l, s.span i

theorem avoids_at (h : avoids l i) (m : s ∈ l) : i ∉ s.keys :=
  fun p => h (List.mem_flatMap.mpr ⟨s,m,p⟩)

theorem aligned (d : l.IsChain Adjacent) (a : avoids l i)
    (p : s ∈ l) (c : i ∈ s.active) : uniform l i := by
  induction l generalizing s with
  | nil => cases p
  | cons x l ih =>
    have n := avoids_at a List.mem_cons_self
    have k : avoids l i := fun u => a (List.mem_append_right x.keys u)
    cases l with
    | nil =>
      simp only [List.mem_singleton] at p
      subst s
      simp [uniform,Stage.span,n,c]
    | cons y l =>
      have v := List.isChain_cons_cons.mp d
      have e := v.1.1 _ n (avoids_at k List.mem_cons_self)
      have u : uniform (y::l) i := by
        rcases List.mem_cons.mp p with rfl|m
        · exact ih v.2 k List.mem_cons_self (e.mp c)
        exact ih v.2 k m c
      intro t m
      rcases List.mem_cons.mp m with rfl|h
      · exact ⟨e.mpr (u y List.mem_cons_self).1,n⟩
      exact u _ h

theorem sorted (d : l.IsChain Adjacent) (p : uniform l i) (q : uniform l j)
    (a : s ∈ l) (c : t ∈ l) (b : Bool) :
    s.order b i ≤ s.order b j ↔ t.order b i ≤ t.order b j := by
  induction l generalizing s t with
  | nil => cases a
  | cons x l ih =>
    cases l with
    | nil => simp only [List.mem_singleton] at a c; rw [a,c]
    | cons y l =>
      have v := List.isChain_cons_cons.mp d
      have r (s) (m : s ∈ x::y::l) : s.order b i ≤ s.order b j ↔ y.order b i ≤ y.order b j := by
        rcases List.mem_cons.mp m with rfl|h
        · apply v.1.2 <;> first | apply p _ (by simp) | apply q _ (by simp)
        exact ih v.2 (fun _ u => p _ (List.mem_cons_of_mem _ u))
          (fun _ u => q _ (List.mem_cons_of_mem _ u)) h List.mem_cons_self
      exact (r s a).trans (r t c).symm

end
end FastLDMI.Global.Delivery
