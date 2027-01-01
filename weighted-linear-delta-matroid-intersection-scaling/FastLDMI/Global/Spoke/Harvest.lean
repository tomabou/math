import FastLDMI.Global.Spoke.Top

/-! # Cached restoration through positive branches -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Spoke
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D : Finset V} {N H R γ β : ℕ} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {a : Axis U} {v : Axis V} {s : Slots U} {X Y : Info V K} {y z : V → K}
    {t : U → K}
    {l : List V} {C' : Finset V} {f : V → ℕ} {m : V → V} {o : V → Engine V K}
    {J F : Matrix U U K} {l₀ : ℤ} {n : ℕ} {p : Engine U K}

    {D₀ : Finset U} {b₀ : V → Finset V} {r₀ : V → Writer V} {n₀ : U → ℕ}

def harvest (a : Axis U) (e : U → V) (ind : V → U)
    (lookup : U → Pulse (Finset U)) (m : V → V) (r : V → Writer V) :
    Writer V := fun i b => do
  let j ← Pulse.read ind i
  let D ← lookup j
  enlistAll a e m r D b

variable {u₀ : U} {op : Heavy.Machine U K} {ind : V → U}

theorem expand {j : U} (v : j ≠ k)
    (f₀ : Badge.Fork (Isle.inside C) X Y e k u₀ x φ l₀ s u op.price)
    (z₀ : Contained (Isle.inside C) X) :
    ∀ i, (∃ b ∈ u.pick j, i ∈ X.output (e b)) ↔ i ∈ Y.output (e j) := by
  intro i
  by_cases w : i ∈ C
  · obtain ⟨i,rfl⟩ := f₀.span.fill _ w
    exact ((f₀.stamp.pick j i).trans (and_iff_right v)).symm
  exact iff_of_false (fun ⟨b,_,t⟩ => (z₀ _ (f₀.span.mem b) _ w).1 t)
    (f₀.off _ (f₀.span.mem j) _ w).1

theorem harvest_ok (a : Axis U)
    (br : Branch P (Isle.inside C) h q M l₀ φ x L)
    (sc : Contained (Isle.inside C) X)
    (b₁ : Badge.Fork (Isle.inside C) X Y e k u₀ x φ l₀ s u op.price)
    (j : Heavy.Issued k s (X.contact x e) (X.probe x e k φ) b (X.price ∘ e)
      (x.q (e k)) u op γ)
    (rev : Function.LeftInverse ind e) (head : e k = h) (best : Top C x.m (e b))
    (w' : ∀ i ∈ sons C x.m, Marks (part C x.m i) i X.output
      (amount γ (part C x.m i)) (r₀ i)) :
    Marks C h Y.output (amount γ C) (harvest a e ind op.lookup x.m r₀) := by
  intro i p r y
  obtain ⟨i,rfl⟩ := b₁.span.fill _ p
  have n : i ≠ k := fun z => r ((congrArg e z).trans head)
  have g := selected br.low b₁.span b₁.layout (j.legal i (by rw [j.covers_all];exact mem_erase.mpr ⟨n,mem_univ _⟩)) a w' y
  have t : (fun z => ∃ l ∈ u.pick i, z ∈ X.output (e l)) = (· ∈ Y.output (e i)) :=
    funext fun z => propext (expand n b₁ sc z)
  rw [t] at g
  unfold harvest
  apply Ensures.mono
  · apply Pulse.fixed (show (Pulse.read ind (e i)).val = i from rev i) (le_refl 3)
    apply Pulse.fixed (j.expand i n).1 (j.expand i n).2
    exact g
  rw [Axis.length_eq,Nat.mul_comm _ 25]
  have := spent b₁.span b₁.layout br best γ
  omega

end
end FastLDMI.Global.Spoke
