import FastLDMI.Global.Seek.Links

/-! # What it means to keep a complete subtree -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Seek
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {T T' : Store V K} {B L M : Matrix V V K} {q r : V → ℤ} {x y : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A B₁ : Node V K} {a' : V → Twig V K}
    {s : List V} {b : Entry V W K} {f : V → ℕ}

    {Y' : Matrix V V K} {w : Book V K} {c : Entry V W K}


abbrev Mask (V : Type) := Slate.Index V Bool

def Ready (C : Finset V) (m : V → V) (keep : Mask V) :=
  ∀ i ∈ sons C m, keep i (part C m i).card = true

inductive Match (D : Finset V) : Node V K → Node V K → Prop
  | point {C h q r} (s : Still D C q r) :
      Match D ⟨C,h,q,.point⟩ ⟨C,h,r,.point⟩
  | pair {C h q r} {F J F' J' : Matrix V V K} (s : Still D C q r)
      (z : ∀ i ∈ C, ∀ j ∈ C, F' i j = F i j) :
      Match D ⟨C,h,q,.pair F J⟩ ⟨C,h,r,.pair F' J'⟩
  | fork {C h q r l φ ψ} {x y : Bed V K} {a a'}
      (s : Still D C q r) (z : Quiet.Mirror (inside C) h h φ ψ x y)
      (kids : ∀ i ∈ sons C y.m, Match D (family C x.m x.q a i) (family C y.m y.q a' i)) :
      Match D ⟨C,h,q,.fork l φ x a⟩ ⟨C,h,r,.fork l ψ y a'⟩

inductive Select (D : Finset V) (keep : Mask V) : Node V K → Node V K → Prop
  | point {C h q r} (s : Still D C q r) :
      Select D keep ⟨C,h,q,.point⟩ ⟨C,h,r,.point⟩
  | pair {C h q r} {F J F' J' : Matrix V V K} (s : Still D C q r)
      (z : ∀ i ∈ C, ∀ j ∈ C, F' i j = F i j) :
      Select D keep ⟨C,h,q,.pair F J⟩ ⟨C,h,r,.pair F' J'⟩
  | fork {C h q r l φ ψ} {x y : Bed V K} {a a'}
      (s : Still D C q r) (z : Quiet.Mirror (inside C) h h φ ψ x y)
      (kids : Ready C y.m keep) :
      Select D keep ⟨C,h,q,.fork l φ x a⟩ ⟨C,h,r,.fork l ψ y a'⟩

variable {keep : Mask V}

theorem Match.key (s : Match D A B₁) : A.key = B₁.key := by cases s <;> rfl
theorem Match.scope (s : Match D A B₁) : A.scope = B₁.scope := by cases s <;> rfl
theorem Match.hub (s : Match D A B₁) : A.hub = B₁.hub := by cases s <;> rfl
theorem Match.safe (s : Match D A B₁) : Still D A.scope A.rates B₁.rates := by
  cases s <;> assumption

theorem Select.key (s : Select D keep A B₁) : A.key = B₁.key := by cases s <;> rfl

theorem member_child
    (z : Member E T ⟨C,h,q,.fork l φ x a⟩) (t : j ∈ sons C x.m) :
    Member E T (family C x.m x.q a j) := by
  obtain ⟨i,s,v⟩ := z
  exact ⟨i,s,(Within.fork t (Within.self _)).trans v⟩

end
end FastLDMI.Global.Seek
