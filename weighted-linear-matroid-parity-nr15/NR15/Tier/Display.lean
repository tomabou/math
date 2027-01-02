import NR15.Tier.Parcel
import NR15.Tier.BlockFull
/-! A linear display of the scalar and all noncentral coordinates. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal
open NR53 NR53.Wedge NR53.Skew NR53.Phys NR53.Branched NR15.Root.Tags
open Finset Classical Matrix
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {x : Hand F} {n : ℕ}
  {j : Fin n} {f : Axis x ↪ Fin n} {price : Fin n → ℤ}
  {Y : Matrix (Fin n) (Fin n) F} {W : Fin n → Fin n → F} {a : Alt Y}
  {raw : Selection (pairs x) → Channel F (Fin n)}

def pin (j : Fin n) (f : Axis x ↪ Fin n) (i : Axis x) :=
  if f i = j then none else some (f i)

def display (F : Type) [Field F] (j : Fin n) (f : Axis x ↪ Fin n) :
    Channel F (Fin n) →ₗ[F] Axis x → F where
  toFun y i := Origin.read j y (pin j f i)
  map_add' y z := by
    funext i
    simp only [Pi.add_apply]
    cases pin j f i <;> simp [Origin.read]
  map_smul' t y := by
    funext i
    simp only [Pi.smul_apply,RingHom.id_apply]
    cases pin j f i <;> simp [Origin.read]

def arms (F : Type) [Field F] (j : Fin n) (f : Axis x ↪ Fin n) :
    (Axis x → F) →ₗ[F] Fin n → F where
  toFun y i := if h : i ≠ j ∧ i ∈ Set.range f then y h.2.choose else 0
  map_add' y z := by funext i; simp only [Pi.add_apply]; split <;> simp
  map_smul' t y := by funext i; simp only [Pi.smul_apply,RingHom.id_apply]; split <;> simp

def restore (F : Type) [Field F] (j : Fin n) (f : Axis x ↪ Fin n) (i : Axis x) :
    (Axis x → F) →ₗ[F] Channel F (Fin n) :=
  (LinearMap.proj i).smulRight (1 : Channel F (Fin n)) +
    (Tree.spoke F j).comp (arms F j f)

theorem display_one (i : Axis x) (h : f i = j) :
    display F j f 1 = axis F i := by
  funext k
  change Origin.read j 1 (pin j f k) = _
  by_cases e : k = i
  · subst k
    simp [pin,h,Origin.read,axis]
  have b : f k ≠ j := fun t => e (f.injective (t.trans h.symm))
  simp [pin,b,Origin.read,axis,e,response]

theorem display_spoke (i : Axis x) (h : f i ≠ j) :
    display F j f (Tree.spoke F j (axis F (f i))) = axis F i := by
  have t : axis F (f i) j = 0 := by simp [axis,Ne.symm h]
  funext k
  change Origin.read j _ (pin j f k) = _
  by_cases b : f k = j
  · have e : k ≠ i := by rintro rfl; contradiction
    rw [pin,ite_eq_left b]
    change vac _ = _
    simp [Tree.vac_spoke,axis,e]
  rw [pin,ite_eq_right b]
  change response (coord F j) _ (f k) = _
  rw [Tree.spoke_read _ _ t]
  simp [axis,Pi.single_apply,f.injective.eq_iff]

namespace Screen
variable (q : Screen x j f price a W raw)
include q

theorem full : Submodule.span F (Set.range (display F j f ∘ raw)) = ⊤ := by
  refine top_unique ?_
  rw [← (Pi.basisFun F (Axis x)).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rw [Pi.basisFun_apply]
  change axis F i ∈ Submodule.span F (Set.range (display F j f ∘ raw))
  by_cases h : f i = j
  · rw [← display_one _ h]
    exact Submodule.subset_span ⟨∅,by rw [Function.comp_apply,q.blank]⟩
  rw [← display_spoke _ h,Set.range_comp,← Submodule.map_span]
  exact Submodule.mem_map_of_mem (q.span i h)

theorem arm (V : Selection (pairs x)) :
    arms F j f (display F j f (raw V)) = response (coord F j) (raw V) := by
  funext i
  simp only [arms,LinearMap.coe_mk,AddHom.coe_mk]
  split
  next h =>
    change Origin.read j _ (pin j f h.2.choose) = _
    rw [pin,h.2.choose_spec,ite_eq_right h.1]
    rfl
  next h => exact (not_ne_iff.mp (mt (q.free V i) h)).symm

theorem back (i : Axis x) (h : f i = j) (V : Selection (pairs x)) :
    restore F j f i (display F j f (raw V)) = raw V := by
  have z : display F j f (raw V) i = vac (raw V) := by
    change Origin.read j _ (pin j f i) = _
    rw [pin,ite_eq_left h]
    rfl
  change display F j f (raw V) i • (1 : Channel F (Fin n)) +
    Tree.spoke F j (arms F j f (display F j f (raw V))) = _
  rw [z,q.arm]
  by_cases v : V = ∅
  · rw [v,q.blank]
    simp [response]
  have t : vac (raw V) = 0 := by rw [q.pure V v,Tree.vac_spoke]
  rw [t,zero_smul,zero_add]
  exact (q.pure V v).symm

theorem tiers {I : Type} {L : I → Selection (pairs x)}
    (t : Tiers F (display F j f ∘ raw) Finset.card L) : Tiers F raw Finset.card L := by
  obtain ⟨i,h⟩ := q.centre
  have b : restore F j f i ∘ (display F j f ∘ raw) = raw := funext (q.back i h)
  refine ⟨LinearIndependent.of_comp (display F j f) t.independent,fun d => ?_⟩
  simpa only [b] using t.map (restore F j f i) d

end Screen

end NR15.Tier.Deal
