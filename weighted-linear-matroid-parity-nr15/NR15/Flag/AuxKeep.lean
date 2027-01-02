import NR15.Flag.AuxNode
import NR15.Flag.FrameContact

/-! Invariants at the two open endpoints of a lifetime transition.
Only the projected contact is required at matched prices. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Flag.Aux
open NR53 NR53.Phys NR53.Phys.Bands NR53.Packing NR53.Front Finset
open NR15.Flag.Ordered
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m R N h : ℕ}
    {x y : Cabinet F} {i j : Fin n} {g : ℕ}

def projected (x : Cabinet F) (a : Node n) (i j : Fin n) :=
  Slice.inside x a.2 i.val j.val -
    Slice.trial x a.2 i.val * Slice.inside x a.2 a.1.val j.val -
    Slice.trial x a.2 j.val * Slice.inside x a.2 i.val a.1.val

def lowerFee (x : Cabinet F) (a : Node n) (i : Fin n) :=
  Slice.wage x (a.2+1) i.val

def target (x y : Cabinet F) (u : Log) (σ : Fin n → Fin m) (a : Node n) : Node m :=
  (σ a.1,depthAt x y u a)

def survives (x : Cabinet F) (u : Log) (i : Fin n) :=
  ∃ a ∈ nodes n x, keeps u a ∧ i ∈ region x a

structure Corresponds (x y : Cabinet F) (σ : Fin n → Fin m)
    (a : Node n) (b : Node m) : Prop where
  site : b ∈ nodes m y
  space : (region x a).image σ = region y b
  depth : ∀ i ∈ region x a,
    a.2 + Level.extent y (σ i).val = b.2 + Level.extent x i.val
  children : ∀ i ∈ region x a, ∀ j : Fin n, Level.label x i.val (a.2+1) = j.val →
    Level.label y (σ i).val (b.2+1) = (σ j).val
  rate : ∀ i ∈ region x a, lowerFee x a i = lowerFee y b (σ i)
  trial : ∀ i ∈ region x a, lowerFee x a i = lowerFee x a a.1 →
    Slice.trial x a.2 i.val = Slice.trial y b.2 (σ i).val
  reduced : ∀ i ∈ region x a, ∀ j ∈ region x a, lowerFee x a i + lowerFee x a j = 0 →
    projected x a i j = projected y b (σ i) (σ j)

structure Retained (x y : Cabinet F) (u : Log) (σ : Fin n → Fin m)
    (hit : Set (Fin n)) : Prop where
  names : ∀ i, survives x u i → u.1 i.val = (σ i).val
  injective : Set.InjOn σ {i | survives x u i}
  color : ∀ i, survives x u i → (i.val < Level.count x ↔ (σ i).val < Level.count y)
  safe : ∀ i, survives x u i → i ∉ hit
  aligned : ∀ a ∈ nodes n x, keeps u a → Corresponds x y σ a (target x y u σ a)
  suffix : ∀ a ∈ nodes n x, keeps u a → ∀ b ∈ nodes n x, a.2 < b.2 →
    b.1 ∈ region x a → keeps u b ∧ ∀ i ∈ region x b,
      Slice.scalar x b.2 i.val = Slice.scalar y (depthAt x y u b) (σ i).val

end NR15.Flag.Aux
