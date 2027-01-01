import FastLDMI.Global.Seek.Kind

/-! # Eliminating the local shape judgment without dependent pattern matching -/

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

    {keep : Mask V} {l' : ℤ} {F F' J J' : Matrix V V K}


def shape (keep : Mask V) (C : Finset V) (h : V) (t t' : Twig V K) :=
  match t,t' with
  | .point,.point => True
  | .pair F _,.pair J _ => ∀ i ∈ C, ∀ j ∈ C, J i j = F i j
  | .fork l φ x _,.fork l' ψ y _ =>
    l' = l ∧ Quiet.Mirror (inside C) h h φ ψ x y ∧ Ready C y.m keep
  | _,_ => False

theorem Select.shape (s : Select D keep A B₁) :
    Seek.shape keep A.scope A.hub A.tree B₁.tree := by
  cases s with
  | point => exact trivial
  | pair _ z => exact z
  | fork _ z y => exact ⟨rfl,z,y⟩

theorem Select.of_shape (m : Still D C q r) (s : Seek.shape keep C h t t') :
    Select D keep ⟨C,h,q,t⟩ ⟨C,h,r,t'⟩ := by
  cases t <;> cases t' <;> simp only [Seek.shape] at s
  · exact .point m
  · exact .pair m s
  obtain ⟨rfl,y,z⟩ := s
  exact .fork m y z

end
end FastLDMI.Global.Seek
