import FastLDMI.Global.Cot.Seed

/-! # Inserting a pair leaf into the ambient physical table -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Cot
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek Vault
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {T T' : Store V K} {B L M : Matrix V V K} {q r : V → ℤ} {x y : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A B₁ : Node V K} {a' : V → Twig V K}
    {s : List V} {b : Entry V W K}

    {Y' : Matrix V V K} {w : Book V K} {c : Entry V W K}

    {keep : Mask V} {l' : ℤ} {F F' J J' : Matrix V V K}

open Delivery
variable {R₀ R₁ : Register V W K} {F₀ F₁ : Matrix W V K} {r₀ : W}
    {cell : Spoke.Cell V K} {gift : Gift V W K} {Z : Info V K} {buckets : Finset ℕ}
    {G : Depot.Grid V W} {pool : List W}

variable {c₀ : Settings V W}

variable {i₁ i₂ : W}

variable {phase : Bool} {s₀ : Duo K} {A₀ A₁ : Matrix W W K}

variable (pair₀ : Arbor.Pair P (inside C) h q L F J) (s₁ : Stock γ d)


include pair₀ s₁

theorem rise_row (b₀ : Basic d C F₀) (m : i ∈ C) (j : V) :
    live d (rise d P h F F₀) i j = dual F i (P.mate i) j := by
  have e := s₁.back.injective.ne pair₀.ne
  rcases (pair₀.two i).mp m with t|t
  · rw [t,live,of_apply,rise,first,b₀.2 h pair₀.hub,b₀.2 _ pair₀.partner]
    simp only [lift,dual,raw,Matrix.col,transpose_apply]
    ring
  rw [t,live,of_apply,rise,second e,b₀.2 h pair₀.hub,b₀.2 _ pair₀.partner,pair₀.returnTo]
  simp only [lift,dual,raw,Matrix.col,transpose_apply,disc_symm F (P.mate h) h]
  ring

theorem rise_seed (b₀ : Basic d C F₀) :
    Sprout (inside C) h q F (seed C h q (live d (rise d P h F F₀))) := by
  apply start
  · intro i p j t
    have k : P.mate i ∈ C := by
      rcases (pair₀.two i).mp p with y|y
      · rw [y];exact pair₀.partner
      rw [y,pair₀.returnTo];exact pair₀.hub
    rw [rise_row pair₀ s₁ b₀ p]
    simp [dual,raw,Matrix.col,transpose_apply,Matrix.one_apply,show i ≠ j from fun e => t (e ▸ p),
      show P.mate i ≠ j from fun e => t (e ▸ k)]
  intro U _ _ e s
  rw [show F.submatrix e e = L.submatrix e e from
    Matrix.ext fun i j => (pair₀.read _ _ (s.mem _) (s.mem _)).symm]
  exact pair_factor pair₀ (fun i j p _ => rise_row pair₀ s₁ b₀ p j) s

end
end FastLDMI.Global.Cot
