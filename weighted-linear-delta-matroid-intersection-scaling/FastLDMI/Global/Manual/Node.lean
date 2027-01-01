import FastLDMI.Global.Slate.Send

/-! # The explicit preorder traversal of the observed tree -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Manual
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {B L M : Matrix V V K} {q r : V → ℤ} {x : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}


structure Node (V K : Type) where
  scope : Finset V
  hub : V
  rates : V → ℤ
  tree : Twig V K

structure Entry (V W K : Type) extends Node V K where
  n : ℕ
  band : ℕ
  follow : Bool
  run : Option (Plan V W K)

abbrev Script (V W K : Type) := List (Entry V W K)

def leaf (W : Type) (C : Finset V) (h : V) (q : V → ℤ) (t : Twig V K) : Entry V W K :=
  ⟨⟨C,h,q,t⟩,C.card,0,false,none⟩

def parent (u : ℕ) (C : Finset V) (h : V) (q : V → ℤ) (t : Twig V K)
    (p : Plan V W K) : Entry V W K :=
  ⟨⟨C,h,q,t⟩,C.card,Depot.level C,decide (u=Depot.level C),some p⟩

def family (C : Finset V) (m : V → V) (q : V → ℤ) (a : V → Twig V K) (i : V) :
    Node V K := ⟨part C m i,i,q,a i⟩

structure Split (C : Finset V) (m : V → V) : Prop where
  source : ∀ i ∈ C, m i ∈ sons C m
  strict : ∀ i, (part C m i).card < C.card
  many : 1 < (sons C m).card
  parts : (∑ i ∈ sons C m, (part C m i).card) = C.card

theorem split_of (r : Branch P (inside C) h q M l φ x L) : Split C x.m :=
  ⟨fun _ => source r.low,decrease r,strict r,partition r.low⟩

def HeavyFirst (l : List V) (C : Finset V) (m : V → V) (h : V) : Prop :=
  Types l C m ∧ l.head? = some h

inductive Outline (v : Axis V) (γ : ℕ) (d : Depot.Grid V W) :
    ℕ → Node V K → Script V W K → Prop
  | point {u C h q} (e : C = {h}) :
      Outline v γ d u ⟨C,h,q,.point⟩ [leaf W C h q .point]
  | pair {u} {C : Finset V} {h q F J} (e : C.card = 2) (z : h ∈ C) :
      Outline v γ d u ⟨C,h,q,.pair F J⟩ [leaf W C h q (.pair F J)]
  | fork {u C h q l φ} {x : Bed V K} {a p order} {s : V → Script V W K}
      (z : h ∈ C) (w : Split C x.m)
      (plan : Prepared v γ d C h x φ l p)
      (first : HeavyFirst order C x.m p.child)
      (kids : ∀ i ∈ sons C x.m, Outline v γ d (Depot.level C) (family C x.m x.q a i) (s i)) :
      Outline v γ d u ⟨C,h,q,.fork l φ x a⟩
        (parent u C h q (.fork l φ x a) p :: order.flatMap s)

structure Whole (v : Axis V) (γ : ℕ) (d : Depot.Grid V W) (C : Finset V)
    (x : Store V K) (s : Script V W K) : Prop where
  layout : ∃ (l : List V) (z : V → Script V W K),
    Types l C x.m ∧
    (∀ i ∈ sons C x.m, Outline v γ d 0 (family C x.m x.q x.nodes i) (z i)) ∧
    s = l.flatMap z

end
end FastLDMI.Global.Manual
