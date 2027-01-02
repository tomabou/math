import NR15.Crag.Arbor

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Wade

open NR53 NR15.Root.High NR15.Root.High.Logbook
open scoped Classical
open Finset Matrix NR53.Skew NR53.Wedge NR53.Wedge.Spin.Crop
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar NR15.Crag
open NR53.Phys.Bands NR15.Flag.Ordered NR15.Flag.Aux
open NR53.Phys.Bands.Level (depth past label)
variable {F : Type} [Field F] [DecidableEq F] {n m a b k l t : ℕ}
  {e : Fin m ↪ Fin n} {i j z : Fin m}
  {p p' q q' : Pile F} {x y : Cabinet F} {r : Fin n → Fin n} {s : Fin m → Fin m}
  {A N : Matrix (Fin n) (Fin n) F} {B : Matrix (Fin m) (Fin m) F}
  {D : Plate F n} {E : Plate F m} {L G : Set (Fin m)}
  {u v : Fin n → Fin n → F} {u' v' : Fin m → Fin m → F}
  {h : Fin n → Pile F} {h' : Fin m → Pile F} {f g : Replace.Packet F}

theorem wideEq {X Y : (Fin m → F) →ₗ[F] (Fin n → F)} {p : Fin m → F}
    (h : Within L p) (u : ∀ i ∈ L, X (axis F i) = Y (axis F i)) : X p = Y p := by
  rw [← Phys.columns p,map_sum,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul,map_smul]
  by_cases y : p i = 0
  · rw [y,zero_smul,zero_smul]
  rw [u i (h i y)]

theorem carries {p : Fin m → F} (c : Within L p) (e : Fin m ↪ Fin n) :
    Within (e '' L) (incl F e p) := by
  intro k h
  by_contra l
  apply h
  rw [← Phys.columns p,map_sum,Finset.sum_apply]
  apply sum_eq_zero
  intro i _
  rw [map_smul,incl_axis,Pi.smul_apply,smul_eq_mul]
  by_cases y : p i = 0
  · rw [y,zero_mul]
  have g : k ≠ e i := fun a => l ⟨i,c i y,a.symm⟩
  simp [axis,g]

theorem carry {p : Fin m → F} (h : Within L p)
    (g : ∀ i ∈ L, u (e i) = incl F e (u' i)) :
    colsMap u (incl F e p) = incl F e (colsMap u' p) := by
  apply wideEq (X:=(colsMap u).comp (incl F e)) (Y:=(incl F e).comp (colsMap u')) h
  intro i a
  simp only [LinearMap.comp_apply,incl_axis,colsMap_axis,g i a]

theorem across {p q : Fin m → F} (l : Within L p) (m : Within G q)
    (g : ∀ i ∈ L, ∀ j ∈ G, A (e i) (e j) = B i j) :
    incl F e p ⬝ᵥ A *ᵥ incl F e q = p ⬝ᵥ B *ᵥ q := by
  conv_lhs => rw [← Phys.columns p,← Phys.columns q,map_sum,map_sum,sum_dotProduct]
  conv_rhs => unfold dotProduct
  apply sum_congr rfl
  intro i _
  rw [map_smul,smul_dotProduct,smul_eq_mul]
  by_cases u : p i = 0
  · rw [u,zero_mul,zero_mul]
  congr 1
  rw [mulVec_sum,dotProduct_sum]
  change _ = ∑ j, B i j * q j
  apply sum_congr rfl
  intro j _
  rw [map_smul,mulVec_smul,dotProduct_smul,smul_eq_mul,mul_comm]
  by_cases t : q j = 0
  · rw [t,mul_zero,mul_zero]
  rw [incl_axis,incl_axis,axis_dot,← g i (l _ u) j (m _ t)]
  exact congrArg (· * q j) (dot_axis (A (e i)) (e j))

end NR15.Wade
