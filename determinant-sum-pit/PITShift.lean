import PITLine
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Log

/-!
# Sparse translations retain a basis of evaluation rows

Only one determinant row is changed at a time. Its cofactor functional is
used in the proof, never by the search. Translation over the infinite
working field suffices, including in positive characteristic.
-/

noncomputable section
set_option autoImplicit false
namespace BoundedRank.PIT
open Algorithm
variable {F : Type} [Field F] {s n k r m : ℕ}

def Sparse (l : ℕ) (v : Point n F) : Prop :=
  ∃ S : Finset (Fin n), S.card ≤ l ∧ On S v

private def part (v : Point n F) (T : Finset (Fin n)) : Point n F :=
  fun i => if i ∈ T then v i else 0

private theorem part_add {v : Point n F} {S T : Finset (Fin n)} (h : On S v) :
    part v T + part v (S \ T) = v := by
  funext i
  by_cases a : i ∈ T
  · simp [part,a]
  · by_cases b : i ∈ S
    · simp [part,a,b]
    · simp [part,a,h i b]

/-- A witness of minimal support forces an independent Boolean cube.
The linear functional is allowed to depend on the common center. -/
private theorem cube [Infinite F] (f : Point n F → Fin r → F)
    (L : Point n F → (Fin r → F) →ₗ[F] F)
    (deg : ∀ v, LineDeg k (fun x => L x (f (x+v))))
    {w : Point n F} {S : Finset (Fin n)} (on : On S w)
    (live : ∃ x, L x (f (x+w)) ≠ 0)
    (small : ∀ T : Finset (Fin n), T.card < S.card → ∀ v, On T v →
      ∀ x, L x (f (x+v)) = 0) :
    2 ^ S.card ≤ r := by
  classical
  let I := ↥S.powerset
  let shift (T : I) := part w (S \ T.val)
  let P (T : I) (b : Point n F) := L (b + -shift T) (f (b + -shift T + w)) ≠ 0
  obtain ⟨b,hb⟩ : ∃ b, ∀ T, P T b := by
    apply simultaneous (d := k)
    · exact fun T => (translate_deg (deg w) (-shift T)).nonzero
    · intro T
      obtain ⟨x,hx⟩ := live
      exact ⟨x+shift T,by simpa [P] using hx⟩
  let rows (U : I) := f (b + part w U.val)
  have li : LinearIndependent F rows := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    by_contra hj
    let nz := Finset.univ.filter fun T : I => c T ≠ 0
    obtain ⟨T,hT,maxT⟩ := nz.exists_max_image (fun T => T.val.card)
      ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
    let x := b + -shift T
    have arg (U : I) : rows U = f (x + (part w U.val + shift T)) := by
      unfold rows x
      congr 1
      abel
    have yes : L x (rows T) ≠ 0 := by
      rw [arg, show part w T.val + shift T = w from part_add on]
      exact hb T
    have no (U : I) (hne : U ≠ T) (hu : c U ≠ 0) : L x (rows U) = 0 := by
      have le : U.val.card ≤ T.val.card :=
        maxT U (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩)
      have ns : ¬ T.val ⊆ U.val :=
        fun sub => hne (Subtype.ext (Finset.eq_of_subset_of_card_le sub le).symm)
      obtain ⟨i,hi,ni⟩ := Finset.not_subset.mp ns
      have mem : i ∈ S := Finset.mem_powerset.mp T.property hi
      rw [arg]
      apply small (S.erase i) (Finset.card_lt_card (Finset.erase_ssubset mem))
      intro l hl
      by_cases eq : l = i
      · subst l
        simp [part,shift,hi,ni]
      · have out : l ∉ S := fun h => hl (Finset.mem_erase.mpr ⟨eq,h⟩)
        simp [part,shift,on l out]
    have e := congrArg (L x) hc
    rw [map_sum,map_zero,Finset.sum_eq_single T] at e
    · rw [map_smul,smul_eq_mul] at e
      exact mul_ne_zero (Finset.mem_filter.mp hT).2 yes e
    · intro U _ ne
      by_cases hu : c U = 0
      · simp [hu]
      · rw [map_smul,no U ne hu,smul_zero]
    · simp
  simpa only [I,Fintype.card_coe,Finset.card_powerset,Module.finrank_pi,Fintype.card_fin]
    using li.fintype_card_le_finrank

theorem sparse_functional [Infinite F] (f : Point n F → Fin r → F)
    (L : Point n F → (Fin r → F) →ₗ[F] F)
    (deg : ∀ v, LineDeg k (fun x => L x (f (x+v))))
    (live : ∃ v x, L x (f (x+v)) ≠ 0) :
    ∃ v, Sparse (Nat.log 2 r) v ∧ ∃ x, L x (f (x+v)) ≠ 0 := by
  classical
  let possible (T : Finset (Fin n)) := ∃ v, On T v ∧ ∃ x, L x (f (x+v)) ≠ 0
  let family := Finset.univ.filter possible
  obtain ⟨a,ha⟩ := live
  have ne : family.Nonempty :=
    ⟨Finset.univ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,by simp [On],ha⟩⟩
  obtain ⟨S,hS,best⟩ := family.exists_min_image Finset.card ne
  obtain ⟨w,on,hw⟩ := (Finset.mem_filter.mp hS).2
  refine ⟨w,⟨S,Nat.le_log_of_pow_le (by decide) (cube f L deg on hw ?_),on⟩,hw⟩
  intro T lt v h x
  by_contra hne
  exact (Nat.not_le_of_gt lt) (best T
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,v,h,x,hne⟩))

/-- Evaluate the chosen rows at a common center and restrict to the chosen columns. -/
def minor (f : Point n F → Fin s → F) (b : Fin r → Fin s)
    (v : Fin r → Point n F) (x : Point n F) : Mat r r F :=
  Matrix.of fun i j => f (x + v i) (b j)

theorem minor_deg {f : Point n F → Fin s → F}
    (deg : ∀ j, LineDeg m (fun x => f x j)) (b : Fin r → Fin s) (v : Fin r → Point n F) :
    LineDeg (r*m) (fun x => (minor f b v x).det) :=
  LineDeg.det (A := minor f b v) fun i j => translate_deg (deg (b j)) (v i)

private def replace (M : Mat r r F) (i : Fin r) : (Fin r → F) →ₗ[F] F where
  toFun u := (M.updateRow i u).det
  map_add' := Matrix.det_updateRow_add M i
  map_smul' := Matrix.det_updateRow_smul M i

private theorem replace_eq (f : Point n F → Fin s → F) (b : Fin r → Fin s)
    (v : Fin r → Point n F) (i : Fin r) (w x : Point n F) :
    replace (minor f b v x) i (fun j => f (x+w) (b j)) =
      (minor f b (Function.update v i w) x).det := by
  change Matrix.det _ = _
  congr 1
  ext a j
  by_cases h : a = i
  · subst a
    rw [Matrix.updateRow_self]
    simp [minor]
  · rw [Matrix.updateRow_ne h]
    simp [minor,h]

theorem sparse_minor [Infinite F] {f : Point n F → Fin s → F}
    (deg : ∀ j, LineDeg m (fun x => f x j)) (b : Fin r → Fin s)
    (initial : ∃ v x, (minor f b v x).det ≠ 0) :
    ∃ v, (∀ i, Sparse (Nat.log 2 r) (v i)) ∧ ∃ x, (minor f b v x).det ≠ 0 := by
  classical
  suffices aux : ∀ T : Finset (Fin r), ∃ v, (∀ i ∈ T, Sparse (Nat.log 2 r) (v i)) ∧
      ∃ x, (minor f b v x).det ≠ 0 by
    simpa using aux Finset.univ
  intro T
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨v,hv⟩ := initial
    exact ⟨v,by simp,hv⟩
  | @insert i T ni ih =>
    obtain ⟨v,hv,x,hx⟩ := ih
    let g (u : Point n F) (j : Fin r) := f u (b j)
    let L (z : Point n F) := replace (minor f b v z) i
    have eq (w z : Point n F) : L z (g (z+w)) =
        (minor f b (Function.update v i w) z).det := replace_eq f b v i w z
    have h (w : Point n F) : LineDeg (r*m) (fun z => L z (g (z+w))) := by
      simp only [eq]
      exact minor_deg deg _ _
    obtain ⟨w,hw,z,hz⟩ := sparse_functional g L h
      ⟨v i,x,by simpa only [eq,Function.update_eq_self] using hx⟩
    refine ⟨Function.update v i w,?_,z,by rwa [← eq]⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | mem
    · rwa [Function.update_self]
    · rw [Function.update_of_ne (show j ≠ i from fun e => ni (e ▸ mem))]
      exact hv j mem

/-- The dimension of the space of all evaluation rows. -/
def dim (f : Point n F → Fin s → F) :=
  Module.finrank F (Submodule.span F (Set.range f))

theorem dim_le (f : Point n F → Fin s → F) : dim f ≤ s := by
  simpa [dim, Module.finrank_pi] using (Submodule.span F (Set.range f)).finrank_le

theorem basis_minor [Infinite F] {f : Point n F → Fin s → F}
    (deg : ∀ j, LineDeg m (fun x => f x j)) :
    ∃ (b : Fin (dim f) → Fin s) (v : Fin (dim f) → Point n F),
      (∀ i, Sparse (Nat.log 2 s) (v i)) ∧ ∃ x, (minor f b v x).det ≠ 0 := by
  classical
  obtain ⟨I,u,_,span,li⟩ := exists_linearIndependent' F f
  letI : Finite I := li.finite
  letI := Fintype.ofFinite I
  let A : Matrix I (Fin s) F := Matrix.of (f ∘ u)
  have ra : A.rank = dim f := by
    rw [Matrix.rank_eq_finrank_span_row]
    change Module.finrank F (Submodule.span F (Set.range (f ∘ u))) = _
    rw [span,dim]
  obtain ⟨a,b,hab⟩ := minorOfRank A _ ra
  have ini : ∃ v x, (minor f b v x).det ≠ 0 :=
    ⟨u ∘ a,0,by simpa [A,minor,Matrix.submatrix] using hab⟩
  obtain ⟨v,hv,nz⟩ := sparse_minor deg b ini
  refine ⟨b,v,fun i => ?_,nz⟩
  obtain ⟨T,hT,on⟩ := hv i
  exact ⟨T,hT.trans (Nat.log_mono_right (dim_le f)),on⟩

theorem minor_separates {f : Point n F → Fin s → F} {b : Fin (dim f) → Fin s}
    {v : Fin (dim f) → Point n F} {x : Point n F} (h : (minor f b v x).det ≠ 0)
    (L : (Fin s → F) →ₗ[F] F) (nz : ∃ u, L (f u) ≠ 0) :
    ∃ i, L (f (x + v i)) ≠ 0 := by
  let A : Mat (dim f) s F := Matrix.of fun i => f (x + v i)
  have le : Submodule.span F (Set.range A.row) ≤ Submodule.span F (Set.range f) := by
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨x + v i,rfl⟩
  have rev : dim f ≤ A.rank := minorBound A (a := id) (b := b) h
  rw [Matrix.rank_eq_finrank_span_row] at rev
  have eq := Submodule.eq_of_le_of_finrank_le le rev
  by_contra! bad
  have kill : Submodule.span F (Set.range A.row) ≤ LinearMap.ker L := by
    rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact bad i
  rw [eq] at kill
  obtain ⟨u,hu⟩ := nz
  exact hu (kill (Submodule.subset_span (Set.mem_range_self u)))

end BoundedRank.PIT
