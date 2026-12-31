import Rank2.UniformExtension.TowerStep

/-! A one-step tower invariant over arbitrary finite fields. Its two
runtime scalars suffice to construct all higher extension polynomials.
No finite enumeration of an extension field occurs in this module. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineTower
open UniformExtension
variable {K : Type} [Field K] {p : ℕ}

structure Seed (K : Type) [Field K] (p : ℕ) where
  D : K
  bias : K
  root : ∀ x : K, x^2 ≠ D + linear p K*x
  binary : p = 2 → (2:K) = 0
  offset : p ≠ 2 → ¬ IsSquare (bias^2-D)

namespace Seed
variable (s : Seed K p)

abbrev Up := Double p s.D

instance integral : Fact (∀ x : K, x^2 ≠ s.D + linear p K*x) := ⟨s.root⟩

theorem upFinite [Finite K] : Finite (Up s) :=
  Finite.of_equiv _ (QuadraticAlgebra.equivProd s.D (linear p K)).symm

def higher : Up s := if p = 2 then ⟨0,s.D⟩ else ⟨s.bias,1⟩

theorem odd (hp : p ≠ 2) : ¬IsSquare (higher s) := by
  rw [higher,ite_eq_right hp]
  exact odd_lift (ite_eq_right hp) (s.offset hp)

theorem noRoot : ∀ x : Up s, x^2 ≠ higher s + linear p (Up s)*x := by
  by_cases hp : p = 2
  · subst p
    have ht := s.root
    simp only [linear,ite_true] at ht
    simp only [higher,linear,ite_true]
    exact even_lift ht (s.binary rfl)
  intro x hx
  apply s.odd hp
  exact ⟨x,by simpa only [linear,hp,ite_false,zero_mul,add_zero,pow_two] using hx.symm⟩

theorem nextBinary : p = 2 → (2:Up s) = 0 := by
  intro he
  simpa only [map_ofNat,map_zero] using congrArg (algebraMap K (Up s)) (s.binary he)

theorem nextOffset [Finite K] (hp : p ≠ 2) : ¬ IsSquare ((0:Up s)^2-higher s) := by
  let _ : Fintype K := Fintype.ofFinite K
  have hn : IsSquare (-1 : Up s) := neg_square s.D (linear p K)
  exact fun h => s.odd hp (by simpa using hn.mul h)

def next [Finite K] : Seed (Up s) p :=
  ⟨s.higher,0,s.noRoot,s.nextBinary,s.nextOffset⟩

end Seed
end Rank2.OnlineTower
