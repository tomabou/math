import FastLDMI.Conjugate.Endpoints
import FastLDMI.Forward.Pivot

open Matrix Finset
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Conjugate
open Polar Arbor Unroll Replay
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D : Finset V} {A B L N G F O : Matrix V V K} {i j : V}
  {n k t : ℕ} {s E : Fin k → Event V K} {o : Event V K} {w : Path P D s}
open Peel Crossing
variable {J : Finset (Fin k)} {a b : Fin k} {U : Finset V} {v : Axis V}
variable {N₀ : ℕ → Matrix V V K} {π : ℕ → V → ℤ} {g : Fin k → Action V K}
  {X : Store V K}
open Fold
local notation "ticket" => (Fold.labels s g π)
local notation "entries" => (Fold.expose v (Response.began w Q) s g (sheet s g π N₀ Q))
open Pulse
variable [DecidableEq K] {ε S Y b₁ c₁ : ℝ} {β R M H u p d : ℕ} {T : MM.Kernels}

def negate (v : Axis V) (A : Matrix V V K) :=
  fill v v fun i j => do let x ← cell A i j; fneg x

theorem negate_spec (v : Axis V) (A : Matrix V V K) :
    (negate v A).Ensures (· = -A) (24*(v.len+1)^2) :=
  ⟨rfl,(fill_time v v (p:=fun i j => do let x ← cell A i j; fneg x) (n:=10)
    (fun _ _ => le_rfl)).trans (by nlinarith)⟩

def middle (v : Axis V) (T : MM.Kernels) (D : Finset V) (A : Matrix V V K) := do
  let J ← negate v A
  let F ← Forward.pivot v T J D
  negate v F

def cost (B C ε : ℝ) (n M H p d : ℕ) :=
  150*(n+1)^2 + Forward.pivotCost B C ε H n p M d .short

theorem pivot (r : Redo.Scale T ε S Y b₁ c₁ v.len v.len H (R*M) M u d)
    (s : Alt A) (t : Alt B) (a : Pivot (-A) D (-B)) :
    (middle v T D A).Ensures (· = B) (cost b₁ c₁ ε v.len M H D.card u) := by
  have h := negate_spec v A
  have x := Forward.pivot_spec (X:=-A) r (alt_neg s) (invertible a) .short
  unfold middle
  apply Ensures.mono (n:=24*(v.len+1)^2+1+(96*(v.len+1)^2+
    Forward.pivotCost b₁ c₁ ε H v.len D.card M u .short+1+24*(v.len+1)^2))
  · apply Pulse.fixed h.1 h.2
    apply x.then_do
    rintro F ⟨_,f⟩
    apply (negate_spec v F).post
    exact fun J y => by rw [y,unique a f (alt_neg s) (alt_neg t),neg_neg]
  unfold cost
  linarith only [show 0 < (v.len+1)^2 by positivity]

theorem inner (r : Redo.Scale T ε S Y b₁ c₁ v.len v.len H (R*M) M u d)
    (φ : PivotAt P Q X.q D) (w : Path P D s) :
    (middle v T D (Table.inBasis (remainder w v) (-P.mat))).Ensures
      (· = Table.inBasis (Ground.turn D (remainder w v)) (-Q.mat))
      (cost b₁ c₁ ε v.len M H D.card u) :=
  pivot r (Table.inBasis_alt (alt_neg φ.old) _) (Table.inBasis_alt (alt_neg φ.new) _)
    (conjugate w v φ)

end
end FastLDMI.Conjugate
