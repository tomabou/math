import NR15.Tier.TrialProjection
/-! The bordered odd response in the ordinary local coordinates,
including the trial coordinate. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal
open NR53 NR53.Wedge NR53.Skew NR53.Phys NR53.Branched NR15.Root.Tags
open Finset Classical Matrix
variable {F : Type} [Field F] [DecidableEq F] {x : Hand F} {n : ℕ}
  {j : Fin n} {f : Axis x ↪ Fin n} {price : Fin n → ℤ}
  {Y : Matrix (Fin n) (Fin n) F} {W : Fin n → Fin n → F} {a : Alt Y}
variable {raw : Selection (pairs x) → Channel F (Fin n)}
  {T : Selection (pairs x) → Option (Axis x) → F}

def direct (j : Fin n) (f : Axis x ↪ Fin n) (price : Fin n → ℤ) :=
  Origin.level price j ∘ pin j f

structure Trials (x : Hand F) (j : Fin n) (f : Axis x ↪ Fin n) (price : Fin n → ℤ)
    (Y : Matrix (Fin n) (Fin n) F) (W : Fin n → Fin n → F)
    (raw : Selection (pairs x) → Channel F (Fin n))
    (T : Selection (pairs x) → Option (Axis x) → F) : Prop where
  line : ∀ V, Response F (check x (Y.submatrix f f) (probe j f W) V) (T V)
  zero : ∀ V, decode f W (T V) j = 0
  lower : Lower (direct j f price) (toll x) (publish j f W ∘ T)
  exact : display F j f ∘ raw = equalPart (direct j f price) (toll x) (publish j f W ∘ T)

theorem Screen.trials (q : Screen x j f price a W raw) :
    ∃ T, Trials x j f price Y W raw T := by
  choose l t m lo e using q.watch
  choose z v eq b using fun V => readout a W j (t V) (m V)
  refine ⟨z,v,?_,?_,?_⟩
  · intro V
    rw [← b]
    exact response_zero _
  · intro V i h
    rw [Function.comp_apply,← eq]
    exact not_ne_iff.mp fun r => (not_le.mpr h) (lo V (pin j f i) r)
  funext V i
  rw [Function.comp_apply,equalPart,Function.comp_apply,← eq]
  exact congrFun (e V) (pin j f i)

def restrict (j : Fin n) (f : Axis x ↪ Fin n) (k : Axis x)
    (L : (Fin n → F) →ₗ[F] Fin n → F) : (Axis x → F) →ₗ[F] Option (Axis x) → F where
  toFun v := cons (v k) (L (arms F j f v) ∘ f)
  map_add' v y := by ext (i|i) <;> simp
  map_smul' t v := by ext (i|i) <;> simp

theorem decode_expansion (f : Axis x ↪ Fin n) (W : Fin n → Fin n → F)
    (z : Option (Axis x) → F) (k : Fin n) :
    decode f W z k = ∑ l, z (some l) * W (f l) k := by
  change extend W (∑ i, z (some i) • axis F (f i)) k = _
  rw [map_sum]
  simp only [Finset.sum_apply,map_smul,extend_axis,Pi.smul_apply,smul_eq_mul]

namespace Trials
variable (t : Trials x j f price Y W raw T)
include t

theorem left (k : Axis x) (r : f k = j)
    (h : ∀ i l, W (f i) l ≠ 0 → l ∈ Set.range f)
    (inj : Function.Injective (extend (F:=F) W)) :
    ∃ L : (Axis x → F) →ₗ[F] Option (Axis x) → F, ∀ V, L (publish j f W (T V)) = T V := by
  obtain ⟨L,b⟩ := (extend (F:=F) W).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  refine ⟨restrict j f k L,?_⟩
  intro V
  have e : arms F j f (publish j f W (T V)) = decode f W (T V) := by
    funext l
    simp only [arms,LinearMap.coe_mk,AddHom.coe_mk]
    split
    next u =>
      change (if f u.2.choose = j then (T V) none else decode f W (T V) (f u.2.choose)) = _
      rw [u.2.choose_spec,ite_eq_right u.1]
    next u =>
      by_cases w : l = j
      · rw [w,t.zero]
      have n : l ∉ Set.range f := fun g => u ⟨w,g⟩
      rw [decode_expansion]
      symm
      exact sum_eq_zero fun i _ => mul_eq_zero_of_right _ (not_ne_iff.mp (mt (h i l) n))
  funext i
  change cons (publish j f W (T V) k) (L (arms F j f (publish j f W (T V))) ∘ f) i = _
  rw [e]
  cases i with
  | none =>
    change (if f k = j then _ else _) = _
    rw [ite_eq_left r]
  | some i =>
    change L.comp (extend W) (gather F f ((T V) ∘ some)) (f i) = _
    rw [b,LinearMap.id_apply,gather_tag f.injective]
    rfl

end Trials
end NR15.Tier.Deal
