import FastLDMI.Global.Windowed.Move
import FastLDMI.Global.Cot.Run

/-! # Semantic sweep in preorder, oriented from full to partially full -/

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


def Unaltered (R₀ R₁ : Register V W K) (A : Node V K) : Prop :=
  ∀ i k, (i,k) ≠ A.key → R₀ i k = R₁ i k

def writing (ω : Axis W) (γ : ℕ) (A : Node V K) (p : Plan V W K) :=
  Slate.price ω.len γ (depth A - 1) A.scope.card p.sheet.side.length

def Action (phase : Bool) (c₀ : Settings V W) (ω : Axis W) (solver : Solver K) (P : Input V K)
    (b : Entry V W K) (R₀ : Register V W K) (F₀ : Matrix W V K)
    (R₁ : Register V W K) (F₁ : Matrix W V K) : Prop :=
  match b.run with
  | none => if phase then Cot.Did true c₀ ω P b R₁ F₁ R₀ F₀
    else R₁ = R₀ ∧ Cot.Did false c₀ ω P b R₀ F₀ R₁ F₁
  | some p => ∃ gift, board R₀ b.toNode = some (Slate.save gift) ∧
    if phase then
      (emitter c₀.v ω solver (Slate.packet c₀.d P F₁ p) R₁).Ensures
        (· = (gift.up,R₀)) (writing ω c₀.γ b.toNode p) ∧ F₀ = gift.up.image F₁ ∧
      (∀ w, ¬area c₀.d b.scope w → F₀ w = F₁ w)
    else R₁ = R₀ ∧ F₁ = gift.down.image F₀

structure Event (phase : Bool) (c₀ : Settings V W) (ω : Axis W) (solver : Solver K)
    (P : Input V K) (keep : Mask V) (b : Entry V W K)
    (R₀ : Register V W K) (F₀ : Matrix W V K)
    (R₁ : Register V W K) (F₁ : Matrix W V K) : Prop where
  one : Unaltered R₀ R₁ b.toNode
  run : if keep b.hub b.scope.card then R₁ = R₀ ∧ F₁ = F₀
    else Action phase c₀ ω solver P b R₀ F₀ R₁ F₁

inductive Sweep (phase : Bool) (c₀ : Settings V W) (ω : Axis W) (solver : Solver K)
    (P : Input V K) (keep : Mask V) : Script V W K →
    Register V W K → Matrix W V K → Register V W K → Matrix W V K → Prop
  | nil (R F) : Sweep phase c₀ ω solver P keep [] R F R F
  | cons {b S R F R' F' R'' F''} (e : Event phase c₀ ω solver P keep b R F R' F')
      (r : Sweep phase c₀ ω solver P keep S R' F' R'' F'') :
      Sweep phase c₀ ω solver P keep (b::S) R F R'' F''

theorem Sweep.append
    (a : Sweep phase c₀ ω solver P keep S R₀ F₀ R₁ F₁)
    (u : Sweep phase c₀ ω solver P keep S₁ R₁ F₁ R₂ F₂) :
    Sweep phase c₀ ω solver P keep (S ++ S₁) R₀ F₀ R₂ F₂ := by
  induction a with
  | nil => exact u
  | cons x _ ih => exact .cons x (ih u)

theorem Sweep.split
    (a : Sweep phase c₀ ω solver P keep (S ++ S₁) R₀ F₀ R₂ F₂) :
    ∃ R F, Sweep phase c₀ ω solver P keep S R₀ F₀ R F ∧
      Sweep phase c₀ ω solver P keep S₁ R F R₂ F₂ := by
  induction S generalizing R₀ F₀ with
  | nil => exact ⟨_,_,.nil ..,a⟩
  | cons b s ih =>
    cases a with
    | cons e f =>
      obtain ⟨_,_,x,y⟩ := ih f
      exact ⟨_,_,.cons e x,y⟩

theorem Sweep.id (k : ∀ b ∈ S, Active keep b.toNode) :
    Sweep phase c₀ ω solver P keep S R₀ F₀ R₀ F₀ := by
  induction S with
  | nil => exact .nil ..
  | cons b s ih =>
    refine .cons ⟨fun _ _ _ => rfl,?_⟩ (ih fun _ p => k _ (List.mem_cons_of_mem _ p))
    rw [if_pos (show keep b.hub b.scope.card from k _ List.mem_cons_self)];exact ⟨rfl,rfl⟩

end
end FastLDMI.Global.Windowed
