import FastLDMI.Global.Seek.Query

/-! # Legality of each comparison in the compiled schedule -/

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


theorem forms (a : Outline v γ d u A S) (p : Live Q A) (g : b ∈ S) :
    Form v γ d Q b := by
  induction a with
  | point z =>
    obtain rfl := List.mem_singleton.mp g
    exact .point
  | pair w z =>
    obtain rfl := List.mem_singleton.mp g
    exact .pair w
  | fork h s q f kids ih =>
    rcases List.mem_cons.mp g with rfl|t
    · obtain ⟨_,y⟩ := live_surface p
      exact .fork q y
    obtain ⟨i,k,r⟩ := List.mem_flatMap.mp t
    have z := List.mem_toFinset.mpr k
    rw [f.1.2] at z
    exact ih i z (p.child z).1 r

theorem spec (w : Whole v γ d C T S) (r : Forest Q (inside C) T L)
    (g : b ∈ S) : Form v γ d Q b := by
  obtain ⟨l,z,t,y,rfl⟩ := w.layout
  obtain ⟨i,k,r'⟩ := List.mem_flatMap.mp g
  have p := List.mem_toFinset.mpr k
  rw [t.2] at p
  exact forms (y i p) ⟨_,child_real r.stored p⟩ r'

end
end FastLDMI.Global.Seek
