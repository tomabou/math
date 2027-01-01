import FastLDMI.Global.Seek.Tag

/-! # Syntax test for branch metadata -/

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


theorem tag_call (v : Axis V) (D : Finset V) (keep : Mask V)
    (driver : Plan V W K → ℤ → (V → K) → Bed V K → Pulse Bool) :
    (tag v D keep C (some p) (.fork l φ x a) (.fork l' ψ y a') driver).val =
      (driver p l φ x).val := by simp [tag]

theorem result_fork (w : Prepared v γ d C h y ψ l' p)
    (z : Live P ⟨C,h,q,t⟩) (m : Still D C q r) (u : Surface Q (inside C) y M) :
    (tag v D keep C (some p) t (.fork l' ψ y a')).val ↔
      shape keep C h t (.fork l' ψ y a') := by
  cases t with
  | point | pair => simp [tag,shape]
  | fork l φ x a =>
    obtain ⟨L,s⟩ := live_surface z
    rw [tag_call v D keep (forks v D keep)]
    exact forks_val w m s u

end
end FastLDMI.Global.Seek
