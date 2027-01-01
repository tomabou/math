import FastLDMI.Global.Spoke.Swap

/-! # Operations on disjoint slices of a single ambient column -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Spoke
open Polar Bundle Arms Arbor Finder Badge Pulse
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {N H R γ β : ℕ} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {a : Axis U} {v : Axis V} {s : Slots U} {X Y : Info V K} {y z : V → K}
    {t : U → K}

abbrev Engine (V K : Type) := (V → K) → Pulse (V → K)

def Paint (C : V → Prop) (A : Matrix V V K) (y z : V → K) :=
  (∀ i, C i → z i = (A *ᵥ y) i) ∧ ∀ i, ¬C i → z i = y i

def Writes (C : V → Prop) (A : Matrix V V K) (n : ℕ) (o : Engine V K) :=
  ∀ y, (o y).Ensures (Paint C A y) n

def InZone (C : V → Prop) (A : Matrix V V K) :=
  ∀ i, C i → ∀ j, ¬C j → A i j = 0

theorem inZone (b : Contained C X) : InZone C X.transform :=
  fun i p j n => (b _ p _ n).2.2.1

theorem Paint.localize (t : Span C e) (g : InZone C A) :
    Paint C A y z ↔ Patch e y z (A.submatrix e e *ᵥ (y ∘ e)) := by
  have v (i) : (A.submatrix e e *ᵥ (y ∘ e)) i = (A *ᵥ y) (e i) :=
    t.sum (fun j => A (e i) j * y j) (fun j n => mul_eq_zero_of_left (g _ (t.mem i) _ n) _)
  constructor
  · rintro ⟨p,q⟩
    exact ⟨fun i => (p _ (t.mem _)).trans (v _).symm,fun i w => q _ (fun h => by
      obtain ⟨j,a⟩ := t.fill _ h
      exact w j a)⟩
  rintro ⟨p,q⟩
  refine ⟨?_,fun i n => q i (fun j r => n (r ▸ t.mem j))⟩
  intro i h
  obtain ⟨i,rfl⟩ := t.fill _ h
  exact (p _).trans (v _)

variable {D : V → Prop}

theorem Paint.add (a : Paint C A y z) {v : V → K} (b : Paint D A z v)
    (q : InZone D A) (r : ∀ i, D i → ¬C i) :
    Paint (fun i => C i ∨ D i) A y v := by
  refine ⟨?_,fun i n => (b.2 i (mt Or.inr n)).trans (a.2 i (mt Or.inl n))⟩
  rintro i (p|p)
  · exact (b.2 i (fun h => r _ h p)).trans (a.1 i p)
  rw [b.1 _ p]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : D j
  · rw [a.2 _ (r _ e)]
  dsimp
  rw [q _ p _ e,zero_mul,zero_mul]

end
end FastLDMI.Global.Spoke
