import FastLDMI.Global.Windowed.Keys

/-! # Stability of the register at outside and retained identifiers -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Windowed
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek Vault
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {T T' : Store V K} {B L M : Matrix V V K} {q r : V → ℤ} {x y : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A B₁ A₁ A₂ : Node V K} {a' : V → Twig V K}
    {s : List V} {b : Entry V W K}

    {Y' : Matrix V V K} {w : Book V K} {c : Entry V W K}

    {keep : Mask V} {l' : ℤ} {F F' J J' : Matrix V V K}

open Delivery
variable {R₀ R₁ : Register V W K} {F₀ F₁ : Matrix W V K} {r₀ : W}
    {cell : Spoke.Cell V K} {gift : Gift V W K} {Z : Info V K} {buckets : Finset ℕ}
    {G : Depot.Grid V W} {pool : List W}

variable {c₀ : Settings V W}

variable {S₁ S₂ : Script V W K} {R₂ : Register V W K} {F₂ : Matrix W V K}

variable {phase : Bool} {solver : Solver K}


theorem Event.fixed (e : Event phase c₀ ω solver P keep b R₀ F₀ R₁ F₁)
    (p : Active keep b.toNode) : R₁ = R₀ ∧ F₁ = F₀ := by
  have x := e.run
  unfold Active at p
  rwa [if_pos p] at x

theorem Event.action (e : Event phase c₀ ω solver P keep b R₀ F₀ R₁ F₁)
    (p : ¬ Active keep b.toNode) : Action phase c₀ ω solver P b R₀ F₀ R₁ F₁ := by
  have x := e.run
  unfold Active at p
  rwa [if_neg p] at x

theorem Sweep.skipped (s : Sweep phase c₀ ω solver P keep S R₀ F₀ R₁ F₁)
    (p : ∀ b ∈ S, Active keep b.toNode) : R₁ = R₀ ∧ F₁ = F₀ := by
  induction s with
  | nil => exact ⟨rfl,rfl⟩
  | cons e _ ih =>
    obtain ⟨rfl,rfl⟩ := e.fixed (p _ List.mem_cons_self)
    exact ih (fun _ h => p _ (List.mem_cons_of_mem _ h))

theorem Sweep.same (s : Sweep phase c₀ ω solver P keep S R₀ F₀ R₁ F₁)
    (p : A.key ∉ keys S) : board R₁ A = board R₀ A := by
  induction s with
  | nil => rfl
  | @cons b S _ _ _ _ _ _ e _ ih =>
    rw [keys,List.map_cons,List.mem_cons,not_or] at p
    exact (ih p.2).trans (e.one _ _ p.1).symm

theorem Sweep.kept (s : Sweep phase c₀ ω solver P keep S R₀ F₀ R₁ F₁)
    (p : Active keep A) : board R₁ A = board R₀ A := by
  induction s with
  | nil => rfl
  | @cons b S _ _ _ _ _ _ e _ ih =>
    by_cases y : A.key = b.toNode.key
    · have t : Active keep b.toNode := by
        change keep b.toNode.key.1 b.toNode.key.2
        rw [← y];exact p
      rw [ih,(e.fixed t).1]
    exact ih.trans (e.one _ _ y).symm

theorem Sweep.constant (s : Sweep false c₀ ω solver P keep S R₀ F₀ R₁ F₁) :
    R₁ = R₀ := by
  induction s with
  | nil => rfl
  | @cons b _ _ _ _ _ _ _ e _ ih =>
    refine ih.trans ?_
    by_cases p : Active keep b.toNode
    · exact (e.fixed p).1
    have z := e.action p
    unfold Action at z
    split at z
    · exact z.1
    obtain ⟨_,_,u⟩ := z
    exact u.1

end
end FastLDMI.Global.Windowed
