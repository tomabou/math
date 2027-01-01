import FastLDMI.Global.Seek.Raw

/-! # Costed syntax tests on leaves -/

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


theorem result_leaf (v : Axis V) (D C : Finset V) (keep : Mask V) (h : V) (t : Twig V K) :
    (tag (W:=W) v D keep C none t .point).val ↔ shape keep C h t .point := by
  cases t <;> simp [tag,shape]

theorem result_pair (v : Axis V) (D C : Finset V) (keep : Mask V) (h : V) (t : Twig V K)
    (F J : Matrix V V K) :
    (tag (W:=W) v D keep C none t (.pair F J)).val ↔ shape keep C h t (.pair F J) := by
  cases t <;> simp [tag,shape,pair_val]

end
end FastLDMI.Global.Seek
