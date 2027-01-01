import FastLDMI.Global.Windowed.Events

/-! # Inserting either a leaf or a positive reported branch -/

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


def Good (P : Input V K) := Alt P.mat ∧ Honest P ∧ EvenLegal P

theorem insert_step (g : Licensed c₀ ω solver) (a₀ : Good P)
    (v : Seek.Form c₀.v c₀.γ c₀.d P b)
    (m : Live P b.toNode) (n : ¬Active keep b.toNode) (f : Loose c₀ R₀ F₀ b.toNode) :
    ∃ R₁ F₁, Event true c₀ ω solver P keep b R₁ F₁ R₀ F₀ ∧
      In c₀ R₀ F₀ b.toNode R₁ F₁ := by
  cases v with
  | @point C h q =>
    obtain ⟨L,m⟩ := m
    change Real P (inside C) h q L .point at m
    cases m with
    | point y =>
      refine ⟨_,_,step_on n (.change _ _ _) ?_,Cot.point_start y f⟩
      exact Cot.point_run (b:=Manual.leaf W C h q .point) true rfl
  | @pair C h q F J _ =>
    obtain ⟨L,m⟩ := m
    change Real P (inside C) h q L (.pair F J) at m
    cases m with
    | pair y =>
      refine ⟨_,_,step_on n (.change _ _ _) ?_,Cot.pair_start y g.deposit f⟩
      exact Cot.pair_run (b:=Manual.leaf W C h q (.pair F J)) true rfl
  | @fork u C h q l φ x a p M y x₀ =>
    obtain ⟨L,m⟩ := m
    have z : Vault.Valid P (fork C h q l φ x a) L := m
    have v := Vault.emit g a₀.1 a₀.2.1 a₀.2.2 z y f
    obtain ⟨gift,e,b⟩ := v.1.1
    refine ⟨_,_,step_on n (emitted y) ?_,v.1.2⟩
    refine ⟨gift,e,⟨Prod.ext b rfl,?_⟩,by rw [← b],v.1.2.2.2⟩
    unfold writing
    rw [y.width]
    exact v.2

end
end FastLDMI.Global.Windowed
