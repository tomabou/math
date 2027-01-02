import NR15.Tier.Display
import NR15.Tier.RealTerm
import NR15.Tier.Submatrix
import NR15.Tier.LocalRead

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
  {raw : Selection (pairs x) → Channel F (Fin n)}

def stamp (x : Hand F) (V : Selection (pairs x)) : Set (Option (Axis x)) :=
  insert none (some '' erased x V)
def probe (j : Fin n) (f : Axis x ↪ Fin n) (W : Fin n → Fin n → F) := fun i => W (f i) j
def decode (f : Axis x ↪ Fin n) (W : Fin n → Fin n → F) :
    (Option (Axis x) → F) →ₗ[F] Fin n → F :=
  (extend W).comp ((gather F f).comp (lookup F some))

def publish (j : Fin n) (f : Axis x ↪ Fin n) (W : Fin n → Fin n → F) :
    (Option (Axis x) → F) →ₗ[F] Axis x → F where
  toFun v i := if f i = j then v none else decode f W v (f i)
  map_add' v t := by ext i; split <;> simp_all
  map_smul' t v := by ext i; split <;> simp_all

def check (x : Hand F) (C : Chart.Form F (pairs x)) (d : Axis x → F)
    (V : Selection (pairs x)) := padded (border C d) (stamp x V)

theorem location (f : Axis x ↪ Fin n) (V : Selection (pairs x)) :
    Option.map f '' stamp x V =
    Set.range (Option.map (f ∘ (Subtype.val : ↥(erased x V) → Axis x))) := by
  ext i
  cases i with
  | none =>
    exact iff_of_true ⟨none,Set.mem_insert _ _,rfl⟩ ⟨none,rfl⟩
  | some i =>
    constructor
    · rintro ⟨_|b,t,e⟩
      · contradiction
      obtain h|⟨k,l,v⟩ := t
      · contradiction
      cases v
      exact ⟨some ⟨b,l⟩,e⟩
    rintro ⟨_|b,t⟩
    · contradiction
    exact ⟨some b.val,Set.mem_insert_of_mem _ ⟨b.val,b.property,rfl⟩,t⟩

theorem readout (a : Alt Y) (W : Fin n → Fin n → F) (j : Fin n)
    {l : List (Fin n)} {V : Selection (pairs x)} (t : l.Nodup)
    (m : {i | i ∈ l} = f '' erased x V) :
    ∃ z, Response F (check x (Y.submatrix f f) (probe j f W) V) z ∧
      display F j f (Origin.pushWord a W l) = publish j f W z ∧
      response (coord F j) (Origin.pushWord a W l) = decode f W z := by
  let d := fun i => W i j
  let y := (matrixForm a).C (term F l)
  let z := response (dotProductEquiv F _ d) y
  let v := cons (vac y) z
  have e : {i | i ∈ l} = Set.range (f ∘ (Subtype.val : ↥(erased x V) → Axis x)) := by
    rw [m,Set.range_comp]
    simp
  have r : Response F (padded (border Y d) (Option.map f '' stamp x V)) v := by
    rw [location]
    exact real_term a d t (fun i => Set.ext_iff.mp e i)
  have h := padded_submatrix (border Y d) (Option.map_injective f.injective) (stamp x V)
  have g := h.symm.transport r
  rw [border_sub] at g
  have sparse : ∀ i ∉ Set.range f, z i = 0 := by
    intro i b
    by_cases l : v = 0
    · exact congrFun l (some i)
    apply (r.line l).kill.1 (some i)
    rintro ⟨_|k,_,u⟩
    · contradiction
    exact b ⟨k,Option.some.inj u⟩
  let w := lookup F (Option.map f) v
  have out : response (coord F j) (Origin.pushWord a W l) = decode f W w := by
    have i : (coord F j).comp (extend W) = dotProductEquiv F _ d := by
      apply (Pi.basisFun F _).ext
      intro k
      rw [Pi.basisFun_apply]
      change coord F j (extend W (axis F k)) = d ⬝ᵥ axis F k
      rw [extend_axis,dot_axis]
      rfl
    rw [Origin.pushWord,Tree.read_push,i]
    change extend W z = extend W (gather F f (z ∘ f))
    rw [gather_pull f.injective z sparse]
  refine ⟨w,g,?_,out⟩
  funext i
  change Origin.read j _ (pin j f i) = if f i = j then w none else decode f W w (f i)
  rw [pin]
  split
  · change vac (Wedge.push _ _) = _
    rw [vac_push]
    rfl
  exact congrFun out _

end NR15.Tier.Deal
