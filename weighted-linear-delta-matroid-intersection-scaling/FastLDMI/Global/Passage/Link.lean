import FastLDMI.Global.Payout.Total

/-! # A two-stage contact test along positive branches -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Passage
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek Vault Windowed Strip Payout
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


def branch (v : Axis V) (A : Node V K) : Finset V :=
  match A.tree with
  | .fork _ _ x _ => part A.scope x.m (hub v A.scope x.m A.hub)
  | _ => ∅

def side (v : Axis V) (A : Node V K) := A.scope.card - (branch v A).card

theorem branch_step (e : descent v A = some B₁) : branch v A = B₁.scope := by
  cases k : A.tree <;> simp only [descent,branch,k] at e ⊢ <;> try contradiction
  obtain ⟨rfl,_,_⟩ := Strip.entered e
  rfl

theorem branch_strict (w : Live P A) (p : ¬ Leaf A) :
    (branch v A).card < A.scope.card ∧ 0 < depth A := by
  obtain ⟨C,h,q,a⟩ := A
  cases a with
  | point | pair => exact (p trivial).elim
  | fork l φ x a =>
    obtain ⟨_,s⟩ := live_surface w
    have t := (hub_ok v s w.center).1
    exact ⟨(w.child t).2,Nat.zero_lt_of_lt (depth_child t)⟩

theorem depth_step (e : descent v A = some B₁) (w : Live P A) :
    depth B₁ < depth A := by
  obtain ⟨C,h,q,a⟩ := A
  cases a with
  | point | pair => cases e
  | fork l φ x a =>
    obtain ⟨_,s⟩ := live_surface w
    simp only [descent] at e
    obtain ⟨rfl,_,_⟩ := Strip.entered e
    exact depth_child (hub_ok v s w.center).1

theorem group (m : Held c₀ R₀ F₀ A Z) (p : ¬ Leaf A) :
    Budget c₀.γ (side c₀.v A) c₀.bands (atStage true R₀ A) (atStage false R₀ A) ∧
    ∃ X Y, Accord c₀.d.real A.scope (branch c₀.v A) X Y (atStage true R₀ A) ∧
      Same A.scope Y Z ∧
      ∀ B₁, descent c₀.v A = some B₁ → Held c₀ R₀ F₀ B₁ X := by
  cases m with
  | point | pair => exact (p trivial).elim
  | @fork C h q l φ x a X Y Z gift p j y z =>
    simp only [side,branch,← y.count,atStage,board,Vault.fork,y.register]
    refine ⟨y.machine.budget,X,Y,y.machine.align,y.localize,fun B₁ e => ?_⟩
    simp only [descent,← y.count] at e
    obtain ⟨rfl,_,_⟩ := Strip.entered e
    exact z _ y.machine.best.1

end
end FastLDMI.Global.Passage
