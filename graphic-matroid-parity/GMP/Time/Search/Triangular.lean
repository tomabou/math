import GMP.Time.Search.Choice
import UMP.CoverVerify

/-!
# Upper support of surviving singleton coordinates

A lexicographically earliest pair pivot has a triangularity property.
The new coordinate of a surviving row involves no old row of larger
index. This is a property of the ordered scan, independent of any
choice of graph representation.
-/

namespace GMP.Search.Roots

open UMP UMP.UnitPhase UMP.Dictionary UMP.Augment Module

variable {F : Type} [Field F] {n m : ℕ}
  {A M : PairMatrix F n m} {s : UMP.Selection m} {Z : Finset (Fin n)}
  {i : Fin m} {x y : ↥Z}

noncomputable def coord (h : Completed A s Z) (z : ↥Z) : (Fin n → F) →ₗ[F] F :=
  h.basis.coord (.inr z)

theorem selected (h : Completed A s Z) (z : ↥Z) {i : Fin m}
    (hi : i ∈ s) (b : Bool) : coord h z (fun a => A a (i,b)) = 0 := by
  change coord h z (augmentedColumns A s Z (.inl (⟨i,hi⟩,b))) = 0
  rw [← h.basis_apply,coord,Basis.coord_apply,Basis.repr_self_apply]
  simp

theorem singleton (h : Completed A s Z) (z : ↥Z) (j : Fin n) (hj : j ∈ Z) :
    coord h z (Pi.single j 1) = if j = z.val then 1 else 0 := by
  change coord h z (augmentedColumns A s Z (.inr ⟨j,hj⟩)) = _
  rw [← h.basis_apply,coord,Basis.coord_apply,Basis.repr_self_apply]
  simp [Subtype.ext_iff]

def Triangular (h : Completed A s Z) : Prop :=
  ∀ z : ↥Z, ∀ j : Fin n, z.val < j → coord h z (Pi.single j 1) = 0

theorem start (A : PairMatrix F n m) : Triangular (initial A) := by
  intro z j hj
  rw [singleton _ _ _ (Finset.mem_univ j),ite_eq_right hj.ne']

theorem pivot_eq {h : Completed A s Z} (ok : Valid h M)
    (g : Completed A (insert i s) (drop Z x y)) (nz : delta M i x.val y.val ≠ 0)
    (z : ↥Z) (keep : z.val ∈ drop Z x y) :
    coord g ⟨z.val,keep⟩ = coord h z -
      (delta M i z.val y.val / delta M i x.val y.val) • coord h x -
      (delta M i x.val z.val / delta M i x.val y.val) • coord h y := by
  apply g.basis.ext
  intro r
  rw [g.basis_apply]
  rcases r with ⟨⟨j,hj⟩,b⟩|⟨j,hj⟩
  · simp only [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    rw [show augmentedColumns A (insert i s) (drop Z x y) (.inl (⟨j,hj⟩,b)) =
      (fun a => A a (j,b)) from rfl,selected g _ hj]
    rcases Finset.mem_insert.mp hj with e|prev
    · subst j
      have col (t : ↥Z) : coord h t (fun a => A a (i,b)) = M t.val (i,b) := (ok _ _ _).symm
      rw [col,col,col]
      field_simp
      cases b <;> unfold delta <;> ring
    · rw [selected h _ prev,selected h _ prev,selected h _ prev]
      ring
  · obtain ⟨ny,hx⟩ := Finset.mem_erase.mp hj
    obtain ⟨nx,old⟩ := Finset.mem_erase.mp hx
    simp only [LinearMap.sub_apply,LinearMap.smul_apply]
    rw [show augmentedColumns A (insert i s) (drop Z x y) (.inr ⟨j,hj⟩) =
      Pi.single j 1 from rfl,singleton g _ _ hj,singleton h _ _ old,singleton h _ _ old,
      singleton h _ _ old,ite_eq_right nx,ite_eq_right ny,smul_zero,smul_zero,sub_zero,sub_zero]

variable [DecidableEq F]

theorem Triangular.step {h : Completed A s Z} (tri : Triangular h) (ok : Valid h M)
    (g : Completed A (insert i s) (drop Z x y))
    (out : findPivot M Z i = some (x,y)) : Triangular g := by
  have nz : delta M i x.val y.val ≠ 0 := sub_ne_zero.mpr (pivot_first out).independent
  intro w j hj
  have incl : drop Z x y ⊆ Z := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  let z : ↥Z := ⟨w.val,incl w.property⟩
  have l : (delta M i z.val y.val / delta M i x.val y.val) • coord h x (Pi.single j 1) = 0 := by
    by_cases e : delta M i z.val y.val = 0
    · simp [e]
    rw [tri _ _ ((pivot_left out z e).trans_lt hj),smul_zero]
  have r : (delta M i x.val z.val / delta M i x.val y.val) • coord h y (Pi.single j 1) = 0 := by
    by_cases e : delta M i x.val z.val = 0
    · simp [e]
    rw [tri _ _ ((pivot_right out z e).trans_lt hj),smul_zero]
  have eq := pivot_eq ok g nz z w.property
  change coord g w = _ at eq
  rw [eq,LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.smul_apply,l,r,tri z j hj,sub_zero,sub_zero]

end GMP.Search.Roots

