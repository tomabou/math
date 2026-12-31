import NR53.Descend
import Mathlib.RingTheory.Localization.FractionRing

/-! P.4.1, over the given field. The full components have exactly
one independent equation each. Internal realization is stated using
the same physical contacts and the same test criterion. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical
variable {F K I U H : Type} [Field F] [Field K] [Algebra F K] [Fintype I]
  [DecidableEq I] [Fintype U] {D : Family F I U} (R : Hubs D H)

structure Resolution where
  together : H → H → Prop
  eqv : Equivalence together
  full : H → Prop
  dark : H → Prop
  singleton : ∀ {k l}, together k l → ¬full k → k = l
  same : ∀ {k l}, together k l → (full k ↔ full l)
  inactive : ∀ {k}, dark k → ¬full k
  row : H → I → F
  agree : ∀ {k l}, together k l → row k = row l
  supported : ∀ k i, ¬together k (R.ofAxis i) → row k i = 0
  nonzero : ∀ {k}, full k → row k ≠ 0
  span : ∀ x, x ∈ R.W univ D.c ↔
    (∀ k, full k → row k ⬝ᵥ x = 0) ∧
    (∀ i, ¬full (R.ofAxis i) → i ≠ R.hub (R.ofAxis i) ∨ dark (R.ofAxis i) → x i = 0)
  inside : ∀ {k}, full k → ∀ x, x ∈ R.W (univ.filter (fun i => together k (R.tag i))) (row k) ↔
    (∀ i, ¬together k (R.ofAxis i) → x i = 0) ∧ row k ⬝ᵥ x = 0
  source : ∀ x ∈ R.W univ D.c, D.c ⬝ᵥ x = 0
  initial : ∀ i, dark (R.ofAxis i) → D.c i = 0
  pivot : ∀ {k}, ¬full k → ∀ x ∈ R.W univ D.c, (D.B *ᵥ x) (R.hub k) = 0
  silent : ∀ i, dark (R.ofAxis i) → ∀ x ∈ R.W univ D.c, (D.B *ᵥ x) i = 0
  separate : ∀ {k}, full k → ∀ x ∈ R.W univ D.c,
    (∀ i, together k (R.ofAxis i) → x i = 0) →
    ∀ z, (∀ i, ¬together k (R.ofAxis i) → z i = 0) → row k ⬝ᵥ z = 0 →
      z ⬝ᵥ D.B *ᵥ x = 0

def resolve [Infinite K] {t : U → K} (g : (D.over K).Generic t) : R.Resolution where
  together := (R.over K).Linked t
  eqv := ⟨Linked.refl,Linked.symm,Linked.trans⟩
  full := (R.over K).Full t
  dark := (R.over K).Silent t
  singleton e h := e.locked g h
  same e := e.full g
  inactive h p := p (h _ (R.own _))
  row := R.lineRow t
  agree e := line_eq e
  supported k i h := (map_eq_zero_iff _ (algebraMap F K).injective).mp (R.line_here t k _ h)
  nonzero h := line_ne g h
  span _ := descend g
  inside h _ := local_descend g h
  source x h := (map_eq_zero_iff _ (algebraMap F K).injective).mp
    (by rw [RingHom.map_dotProduct]; exact ((target_over g).mp h).input_zero g)
  initial i h := (map_eq_zero_iff _ (algebraMap F K).injective).mp (h.initial g i rfl)
  pivot h x a := (map_eq_zero_iff _ (algebraMap F K).injective).mp
    (by rw [RingHom.map_mulVec]; exact ((target_over g).mp a).contact_zero g (not_ne_iff.mp h))
  silent i h x a := (map_eq_zero_iff _ (algebraMap F K).injective).mp
    (by rw [RingHom.map_mulVec]; exact ((target_over g).mp a).contact_zero g (h i rfl))
  separate h _ p a _ u q := separate_over g h p a u q

theorem shared_pivot : Nonempty R.Resolution := by
  let K := FractionRing (Polynomial F)
  have : Infinite K := Infinite.of_injective _ (IsFractionRing.injective (Polynomial F) K)
  obtain ⟨t,g⟩ := (D.over K).exists_generic
  exact ⟨R.resolve g⟩

end NR53.Skew.Hubs
