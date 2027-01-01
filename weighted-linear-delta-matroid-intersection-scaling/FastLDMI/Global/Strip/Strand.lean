import FastLDMI.Global.Strip.Make

/-! # The permanent sequence for one active size band -/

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


def zeroStage (W K : Type) [Field K] : Stage W K :=
  ⟨∅,fun _ _ => 0,[],[],fun x => Pulse.join x (fun _ => 0)⟩

def readStage (phase : Bool) (o : Option (Item V W K)) : Stage W K :=
  match o with
  | some ⟨_,some (x,y)⟩ => if phase then x else y
  | _ => zeroStage W K

def atStage (phase : Bool) (R : Register V W K) (A : Node V K) :=
  readStage phase (board R A)

def along (phase : Bool) (R : Register V W K) (S : Script V W K) :=
  S.map fun b => atStage phase R b.toNode

def cable (v : Axis V) (R : Register V W K) (C : Finset V) (h : V) (q : V → ℤ) :
    Twig V K → Pack W K
  | .point | .pair .. => []
  | .fork l φ x a =>
    let j := hub v C x.m h
    atStage true R (fork C h q l φ x a) ::
      if (enter (Depot.level C) (family C x.m x.q a j)).isSome then
        cable v R (part C x.m j) j x.q (a j)
      else []

def strand (v : Axis V) (R : Register V W K) (A : Node V K) :=
  cable v R A.scope A.hub A.rates A.tree

def remainder (v : Axis V) (R : Register V W K) (z : Option (Node V K)) :=
  z.elim ([] : Pack W K) (strand v R)

theorem step (u : ℕ) (A : Node V K) (v : Axis V) (R : Register V W K) :
    remainder v R (enter u A) =
      if (enter u A).isSome then strand v R A else [] := by
  cases e : enter u A with
  | none => rfl
  | some B => rw [(entered e).1];rfl

theorem strand_eq (v : Axis V) (R : Register V W K) (p : ¬ Leaf A) :
    strand v R A = atStage true R A :: remainder v R (descent v A) := by
  cases A with
  | mk C h q t =>
    cases t <;> try exact (p trivial).elim
    simp only [descent,step,strand,cable,family,Vault.fork]

theorem strand_nil (v : Axis V) (R : Register V W K) (p : Leaf A) :
    strand v R A = [] := by
  cases A with
  | mk C h q t =>
    cases t <;> first | rfl | exact False.elim p

end
end FastLDMI.Global.Strip
