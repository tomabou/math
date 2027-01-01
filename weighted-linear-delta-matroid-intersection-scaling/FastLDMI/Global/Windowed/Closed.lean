import FastLDMI.Global.Windowed.Mounted

/-! # Downward closure and skipping retained subtrees -/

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


def ClosedUnder (keep : Mask V) (A : Node V K) :=
  ∀ B, Within B A → Active keep B → ∀ E, Within E B → Active keep E

def Cascade (keep : Mask V) (C : Finset V) (T : Store V K) :=
  ∀ A, Member C T A → Active keep A → ∀ B, Within B A → Active keep B

theorem Cascade.closed (s : Cascade keep C T) (v : Member C T A) : ClosedUnder keep A := by
  obtain ⟨i,y,k⟩ := v
  exact fun _ m => s _ ⟨_,y,m.trans k⟩

theorem Cascade.of_rule
    (z : ∀ {E h q l φ x a}, Member C T (fork E h q l φ x a) →
      keep h E.card → ∀ i ∈ sons E x.m, keep i (part E x.m i).card) :
    Cascade keep C T := by
  intro A m t B k
  induction k with
  | self => exact t
  | fork y _ ih => exact ih (member_child m y) (z m t _ y)

theorem idle_cascade (C : Finset V) (T : Store V K) :
    Cascade (idle V) C T := fun _ _ t => (Bool.false_ne_true t).elim

theorem old_cascade (s : Retained D C T T' keep) (u : Forest P (inside C) T L) :
    Cascade keep C T := .of_rule (fun m g _ t => s.old_down u m g t)

theorem new_cascade (s : Retained D C T T' keep) (u : Forest Q (inside C) T' M) :
    Cascade keep C T' := .of_rule (fun m g _ t => s.new_down u m g t)

theorem ClosedUnder.smaller (s : ClosedUnder keep A) (v : Within B₁ A) :
    ClosedUnder keep B₁ := fun _ t => s _ (t.trans v)

theorem held (v : Outline c₀.v c₀.γ c₀.d u A S)
    (w : Live P A) (s : ClosedUnder keep A) (p : Active keep A) :
    Related c₀ ω solver P keep A S := by
  have z (b : Entry V W K) (k : b ∈ S) := s A (.self _) p _ (v.locate k).2
  exact ⟨fun R F y => ⟨_,Sweep.id z,.of_full y p,.unchanged ..⟩,
    fun R F y => ⟨_,_,Sweep.id z,y.full w p,.unchanged ..⟩⟩

end
end FastLDMI.Global.Windowed
