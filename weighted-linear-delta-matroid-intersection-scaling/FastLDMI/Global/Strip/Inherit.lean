import FastLDMI.Global.Strip.Strand

/-! # Equality of the stored sequence on a retained subtree -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Strip
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek Vault Windowed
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

variable {left right mid : Option (Node V K)} {blocks : List (Script V W K)} {δ : ℕ}


theorem entered_same (f : Match D A B₁) (u : ℕ) :
    (enter u B₁).isSome = (enter u A).isSome := by
  cases f <;> simp [enter] <;> split <;> rfl

theorem strand_transfer (v : Axis V) (f : Match D A B₁) (z : Live Q B₁)
    (r : ∀ U, Within U A → board R₁ U = board R₀ U) :
    strand v R₁ B₁ = strand v R₀ A := by
  induction f with
  | point | pair => rfl
  | @fork C h q r₁ l φ ψ x y a a' f m k ih =>
    obtain ⟨_,u⟩ := live_surface z
    have p := (hub_ok v u z.center).1
    have e := same_hub v m z.center
    rw [strand_eq _ _ (by exact fun t => False.elim t),
      strand_eq _ _ (by exact fun t => False.elim t)]
    apply congrArg₂ List.cons
    · exact congrArg (readStage true) (r (fork C h q l φ x a) (.self _))
    simp only [descent,step]
    have q₀ := ih _ p (z.child p).1 (fun _ w => r _ (.fork ((Clay.groups m) ▸ p) w))
    rw [← e,entered_same (k _ p),q₀]

theorem retain (v : Axis V) (o : Forest P (inside E) T L)
    (n : Forest Q (inside E) T' M) (g : Retained D E T T' keep)
    (r : ∀ A, Windowed.Active keep A → board R₁ A = board R₀ A)
    (w : Member E T A) (u : Member E T' B₁) (f : Match D A B₁) :
    strand v R₁ B₁ = strand v R₀ A := by
  have k : Windowed.Active keep A := (g.old o w).mpr ⟨_,u,f⟩
  exact strand_transfer v f (u.live n) (fun _ y => r _ (old_cascade g o _ w k _ y))

end
end FastLDMI.Global.Strip
