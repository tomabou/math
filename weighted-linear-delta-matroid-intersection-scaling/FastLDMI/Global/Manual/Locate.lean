import FastLDMI.Global.Manual.Main

/-! # Which raw observations are stored in the script -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Manual
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {B L M : Matrix V V K} {q r : V → ℤ} {x : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A : Node V K}
    {s : List V} {b : Entry V W K} {f : V → ℕ}


inductive Within : Node V K → Node V K → Prop
  | self (A) : Within A A
  | fork {C h q l φ} {x : Bed V K} {a i A} (s : i ∈ sons C x.m)
      (p : Within A (family C x.m x.q a i)) :
      Within A ⟨C,h,q,.fork l φ x a⟩

def Member (C : Finset V) (x : Store V K) (A : Node V K) :=
  ∃ i ∈ sons C x.m, Within A (family C x.m x.q x.nodes i)

variable {A' B' : Node V K} {U₀ : Store V K}

theorem Within.trans (a : Within A A') (b : Within A' B') : Within A B' := by
  induction b with
  | self => exact a
  | fork s _ ih => exact .fork s (ih a)

theorem Outline.head (z : Outline v γ d u A S) :
    ∃ b ∈ S, b.toNode = A := by
  cases z <;> exact ⟨_,List.mem_cons_self,rfl⟩

theorem Outline.locate (z : Outline v γ d u A S)
    (p : b ∈ S) : b.n = b.scope.card ∧ Within b.toNode A := by
  induction z with
  | point =>
    obtain rfl := List.mem_singleton.mp p
    exact ⟨rfl,.self _⟩
  | pair =>
    obtain rfl := List.mem_singleton.mp p
    exact ⟨rfl,.self _⟩
  | fork _ _ _ f _ ih =>
    rcases List.mem_cons.mp p with rfl|e
    · exact ⟨rfl,.self _⟩
    obtain ⟨i,t,g⟩ := List.mem_flatMap.mp e
    have q := List.mem_toFinset.mpr t
    rw [f.1.2] at q
    obtain ⟨a,w⟩ := ih _ q g
    exact ⟨a,.fork q w⟩

theorem Outline.reach (z : Outline v γ d u A S)
    (p : Within A' A) : ∃ b ∈ S, b.toNode = A' := by
  induction z with
  | point | pair =>
    cases p
    exact ⟨_,List.mem_cons_self,rfl⟩
  | fork _ _ _ f _ ih =>
    cases p with
    | self => exact ⟨_,List.mem_cons_self,rfl⟩
    | fork g r =>
      obtain ⟨b,y,w⟩ := ih _ g r
      exact ⟨b,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,List.mem_toFinset.mp
        (f.1.2.symm ▸ g),y⟩),w⟩

theorem Whole.locate (z : Whole v γ d C U₀ S)
    (p : b ∈ S) : b.n = b.scope.card ∧ Member C U₀ b.toNode := by
  obtain ⟨l,s,t,w,rfl⟩ := z.layout
  obtain ⟨i,y,r⟩ := List.mem_flatMap.mp p
  have g : i ∈ sons C U₀.m := t.2 ▸ List.mem_toFinset.mpr y
  obtain ⟨a,k⟩ := (w i g).locate r
  exact ⟨a,i,g,k⟩

theorem Whole.reach (z : Whole v γ d C U₀ S) (p : Member C U₀ A) :
    ∃ b ∈ S, b.toNode = A := by
  obtain ⟨l,s,t,w,rfl⟩ := z.layout
  obtain ⟨i,g,r⟩ := p
  obtain ⟨b,y,x⟩ := (w i g).reach r
  exact ⟨b,List.mem_flatMap.mpr ⟨i,List.mem_toFinset.mp (t.2.symm ▸ g),y⟩,x⟩

end
end FastLDMI.Global.Manual
