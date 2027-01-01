import FastLDMI.Global.Windowed.Siblings

/-! # Lifting the sweep to a forest of all immediate children -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Windowed
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek Vault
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


def Mounted (c₀ : Settings V W) (R₀ : Register V W K) (F₀ : Matrix W V K)
    (C : Finset V) (T : Store V K) :=
  Holes c₀.d C T.m [] F₀ ∧ ∀ i ∈ sons C T.m, Full c₀ R₀ F₀ (top C T i)

variable (g₀ : Stock c₀.γ c₀.d) (w₀ : Forest P (inside C) T L)
    (t₀ : Types s C T.m)
    (p₀ : ∀ i ∈ sons C T.m, Related c₀ ω solver P keep (top C T i) (z i))
include g₀ w₀ t₀ p₀

theorem to_partial (y : Mounted c₀ R₀ F₀ C T) :
    ∃ F₁, Sweep false c₀ ω solver P keep (s.flatMap z) R₀ F₀ R₀ F₁ ∧
      Ready c₀ keep R₀ F₁ C T ∧ Apart c₀.d C R₀ R₀ F₀ F₁ := by
  have k : ∀ i ∈ s, i ∈ sons C T.m := fun _ u => t₀.2 ▸ List.mem_toFinset.mpr u
  obtain ⟨F₁,t,p,a⟩ := down g₀ t₀.1
    (T:=T) (C:=C) (fun _ r => ⟨_,child_real w₀.stored (k _ r)⟩)
    (fun _ r => p₀ _ (k _ r)) (fun _ r => y.2 _ (k _ r))
  exact ⟨_,t,assemble g₀ w₀ (a.holes t₀ y.1)
    (fun _ r => p _ (List.mem_toFinset.mp (t₀.2.symm ▸ r))),a.apart⟩

theorem to_full (y : Ready c₀ keep R₀ F₀ C T) :
    ∃ R₁ F₁, Sweep true c₀ ω solver P keep (s.flatMap z) R₁ F₁ R₀ F₀ ∧
      Mounted c₀ R₁ F₁ C T ∧ Apart c₀.d C R₀ R₁ F₀ F₁ := by
  have k : ∀ i ∈ s, i ∈ sons C T.m := fun _ u => t₀.2 ▸ List.mem_toFinset.mpr u
  obtain ⟨R₁,F₁,t,p,a⟩ := up g₀ t₀.1
    (T:=T) (C:=C) (fun _ r => ⟨_,child_real w₀.stored (k _ r)⟩)
    (fun _ r => p₀ _ (k _ r)) (fun _ r => y.split w₀ (k _ r))
  exact ⟨_,_,t,⟨a.holes t₀ y.holes,fun _ r => p _ (List.mem_toFinset.mp (t₀.2.symm ▸ r))⟩,a.apart⟩

end
end FastLDMI.Global.Windowed
