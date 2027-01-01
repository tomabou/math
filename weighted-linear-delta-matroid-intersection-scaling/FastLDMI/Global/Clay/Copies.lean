import FastLDMI.Global.Clay.Renew

/-! # Copies of live rows in archive slots -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Clay
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D : Finset V} {N H R γ β : ℕ} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K}  {u : Record U K} {w : Record W K}
    {a : Axis U} {v : Axis V} {s : Slots U} {X Y : Info V K} {y z : V → K}
    {t : U → K}
    {l : List V} {C' : Finset V} {f : V → ℕ} {m : V → V} {o : V → Engine V K}
    {J F : Matrix U U K} {l₀ : ℤ} {n : ℕ}

    {Z : V → Spoke.Cell V K} {ind : V → U} {op : Heavy.Machine U K}
    {D₀ : Finset U}
    {ι : V → W} {d : List U} {D' : List (W → K)} {i' j' p : U} {F' : Matrix W V K}
    {w₀ : Sheet V U W K} {solver : Heavy.Solver U K}
    {ω : Axis W} {p₀ : Press.Layout U W} {src : (U → K) → ℕ → K}

open Delivery
variable {gift : Gift V W K} {S : Finset ℕ} {lo : Finset V}
    {G' E' : Matrix W V K} {Z' : Info V K} {σ τ : Stage W K} {raw : W → V}

variable (t₀ : Installed γ H C h w₀ X Y s op u p src p₀ gift)
    (v₀ : Good γ C h ι w₀)


def Copies (C : Finset V) (ι : V → W) (pool : List W) (X : Info V K)
    (σ : Stage W K) : Prop :=
  ∀ F : Matrix W V K, Saved C ι pool X σ F → ∀ r ∈ pool,
    F r = 0 ∨ ∃ i ∈ C, F r = X.physical i

include t₀ v₀ in
theorem Installed.copies : Copies C ι w₀.pool X gift.up := by
  rintro F ⟨G,q,c,y⟩ r z
  rw [y _ z]
  by_cases p : ∃ i ∈ op.special, r = p₀.archive i
  · obtain ⟨i,s,rfl⟩ := p
    rw [t₀.archive s,t₀.address v₀]
    exact Or.inr ⟨_,v₀.span.mem i,q _ (v₀.span.mem i)⟩
  push Not at p
  have f : ∀ i, r ≠ p₀.live i := by rw [t₀.address v₀]; exact fun i => v₀.pool.off _ z _
  exact Or.inl ((t₀.unmoved f p G).trans (c _ z))

end
end FastLDMI.Global.Clay
