import FastLDMI.Global.Seek.Split

/-! # Comparison by the two stored shape tags -/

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


theorem result (a₀ : Form v γ d Q b)
    (z : Live P ⟨b.scope,b.hub,q,t⟩) (m : Still D b.scope q b.rates) :
    (tag v D keep b.scope b.run t b.tree).val ↔ shape keep b.scope b.hub t b.tree := by
  cases a₀ with
  | point => exact result_leaf .. 
  | pair _ => exact result_pair ..
  | fork w y => exact result_fork w z m y

theorem tag_val (a₀ : Form v γ d Q b)
    (z : Live P ⟨b.scope,b.hub,q,t⟩) (m : Still D b.scope q b.rates) :
    (tag v D keep b.scope b.run t b.tree).val ↔
      Select D keep ⟨b.scope,b.hub,q,t⟩ b.toNode :=
  (result a₀ z m).trans ⟨Select.of_shape m,fun e => e.shape⟩

end
end FastLDMI.Global.Seek
