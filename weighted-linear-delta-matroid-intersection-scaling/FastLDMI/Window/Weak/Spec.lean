import FastLDMI.Tier.Clipped
import FastLDMI.Tier.Advance
import FastLDMI.Motion.Code.Scope
import FastLDMI.Maintain.Unit
import FastLDMI.Pulse.Rule
import FastLDMI.Numeric.Dispatch.Weights

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Tier
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {n m b κ : ℕ} {θ c : ℤ} {x y : Store V K} {P : Book V K} {Y : Bin V K}
  {L M : Polar.Change V K} {t : Finset V} {g : V → V} {A : Matrix V V K}

/-! # Common motion on a partially sealed forest for weak price repair

The coordinate change is implicit. Its action on an arbitrary square
array is available as a paid procedure. Only this procedure and the
updated physical store are returned. -/

namespace Weak

abbrev Action (V K : Type) := Matrix V V K → Pulse (Matrix V V K)

abbrev Algorithm (V K : Type) := Axis V → Store V K → (V → V) → (V → Option V) →
    (V → V) → Finset V → ℕ → Pulse (Store V K × Action V K)

def Idle (g : V → V) (t : Finset V) (i : V) := ∀ j ∈ t, g j ≠ g i

structure Place (x : Store V K) (g : V → V) : Prop where
  contact : LocalTo g x.B
  root : ∀ i, g (x.m i) = g i

structure Effect (P : Book V K) (x y : Store V K) (L M : Polar.Change V K)
    (g : V → V) (t : Finset V) (b : ℕ) (A : Matrix V V K) : Prop where
  total : slide y.B * M = basis A * (slide x.B * L)
  unit : IsUnit A.det
  forward : Respects y.q (fun i => x.q i + b) A
  back : Respects x.q (fun i => y.q i + b) A⁻¹
  loc : LocalTo g A
  rev : LocalTo g A⁻¹
  low : ∀ i ∈ t, y.q i = x.q i - b
  other : ∀ i, P.mate i = i → i ∉ t → y.q i = x.q i
  row : ∀ i, P.mate i = i ∨ Idle g t i → ∀ j, A i j = (1 : Matrix V V K) i j
  col : ∀ i, P.mate i = i ∨ Idle g t i → ∀ j, A j i = (1 : Matrix V V K) j i
  price : ∀ i, Idle g t i → y.q i = x.q i
  root : ∀ i, Idle g t i → y.m i = x.m i
  stay : ∀ i, Idle g t i → x.m i = i → y.nodes i = x.nodes i
  base : ∀ i, Idle g t i → ∀ j, y.B i j = x.B i j

structure Safe (P : Book V K) (Y : Bin V K) (x : Store V K) (L : Polar.Change V K)
    (g : V → V) (t : Finset V) (b : ℕ) : Prop where
  stop : ∀ {y M A r}, r < b → Cache P Y All y M → Place y g →
    Effect P x y L M g t r A → Stopped y.m (tight y.q y.B) t
  single : ∀ {y M A r}, r < b → Cache P Y All y M → Place y g →
    Effect P x y L M g t r A → ∀ i, P.mate i = i →
      Stopped y.m (tight y.q y.B) (insert i t)

structure Given (m : ℕ) (P : Book V K) (Y : Bin V K) (x : Store V K)
    (L : Polar.Change V K) (g : V → V) (t : Finset V) (b : ℕ) (θ : ℤ) : Prop where
  cache : Cache P Y All x L
  normal : Normal m Y All x
  clear : Tier.Clear Y All x θ
  margin : (b : ℤ) ≤ θ
  place : Place x g
  active : ∃ c, Active P.toInput x t c
  safe : Safe P Y x L g t b

def Done (m : ℕ) (P : Book V K) (Y : Bin V K) (x : Store V K)
    (L : Polar.Change V K) (g : V → V) (t : Finset V) (b : ℕ) (θ : ℤ) (fee : ℕ)
    (o : Store V K × Action V K) :=
  Normal m Y All o.1 ∧ Tier.Clear Y All o.1 (θ - b) ∧ Place o.1 g ∧
    ∃ M A, Cache P Y All o.1 M ∧ Effect P x o.1 L M g t b A ∧
      ∀ E, (o.2 E).Ensures (· = E * A⁻¹) fee

def charge (n κ b : ℕ) := κ * (n+1)^2 * Numeric.Dispatch.root b

structure Service (n κ : ℕ) (alg : Algorithm V K) : Prop where
  run : ∀ (v : Axis V) {m P Y x L g t b θ}, v.len ≤ n → b ≤ n →
    Given m P Y x L g t b θ → (alg v x P.mate Y.owner g t b).Ensures
      (Done m P Y x L g t b θ (charge n κ b)) (charge n κ b)

end Weak

end
end FastLDMI.Gliding
