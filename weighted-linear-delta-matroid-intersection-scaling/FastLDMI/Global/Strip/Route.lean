import FastLDMI.Global.Windowed.Access

/-! # A path through the same size band in the preorder traversal -/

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


def enter (u : ℕ) (A : Node V K) : Option (Node V K) :=
  match A.tree with
  | .fork .. => if u = Depot.level A.scope then some A else none
  | _ => none

def descent (v : Axis V) (A : Node V K) :=
  match A.tree with
  | .fork _ _ x a =>
    enter (Depot.level A.scope) (family A.scope x.m x.q a (hub v A.scope x.m A.hub))
  | _ => none

def source (b : Entry V W K) :=
  if b.follow then some b.toNode else none

inductive Route (v : Axis V) :
    Option (Node V K) → Script V W K → Option (Node V K) → Prop
  | nil (p) : Route v p [] p
  | cons {b S r} (tail : Route v (descent v b.toNode) S r) :
      Route v (source b) (b::S) r

theorem Route.append (p : Route v left S mid) (q : Route v mid S₁ right) :
    Route v left (S++S₁) right := by
  induction p with
  | nil => exact q
  | cons _ ih => exact .cons (ih q)

theorem Route.many (y : ∀ i ∈ s, Route v none (z i) none) :
    Route v none (s.flatMap z) none := by
  induction s with
  | nil => exact .nil _
  | cons i s ih =>
    exact (y i List.mem_cons_self).append (ih fun _ t => y _ (List.mem_cons_of_mem _ t))

theorem side_drop (t : Spoke.Top C m j) (w : i ∈ sons C m) (z : i ≠ j) :
    enter (Depot.level C) (family C m q a i) = none := by
  have h := above (card_pos.mpr ⟨_,childAt w⟩) (gap t w z)
  simp only [enter,family]
  cases a i <;> simp [Ne.symm h.ne]

theorem start_root (A : Node V K) : enter 0 A = none := by
  cases h : A.tree <;> simp [enter,h,Depot.level]

end
end FastLDMI.Global.Strip
