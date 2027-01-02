import NR15.Tier.ReducedKernel
import NR15.Tier.Normalize

/-! Static condensation on numerical grids. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Stream
open NR53 NR53.Skew NR53.Elim Matrix Finset
variable {F : Type} [Field F]

def ids (n : ℕ) (v : Mem Bool) : Finset (Fin n) := univ.filter (fun i => v i.val)

@[simp] theorem mem_ids {n : ℕ} (v : Mem Bool) (i : Fin n) : i ∈ ids n v ↔ v i.val = true := by
  simp [ids]

def mask (n : ℕ) (X : Grid F) (v : Mem Bool) :=
  rectangle n n (fun i j => if v i && v j then X i j else 0)

theorem mask_eq (n : ℕ) (X : Grid F) (v : Mem Bool) :
    block n n (mask n X v) = square (block n n X) (ids n v) := by
  ext i j
  simp [square,mask,block]

def pivotMask [DecidableEq F] (n : ℕ) (X : Grid F) :=
  let t := eliminate n n n X
  let b := back n n t.1
  tab false n (fun i => decide (b i < n))

theorem pivot_mem [DecidableEq F] (n : ℕ) (X : Grid F) :
    (ids n (pivotMask n X) : Set (Fin n)) =
      Set.range (Profile.pivot n n (eliminate n n n X)) := by
  let A := eliminate n n n X
  ext i
  have e : i ∈ ids n (pivotMask n X) ↔ back n n A.1 i.val < n := by
    simp [pivotMask,i.isLt,A]
  rw [mem_coe,e]
  constructor
  · intro g
    by_contra t
    have z : ∀ j < n, A.1 j ≠ i.val := by
      intro j l h
      have m : A.1 j < n := h.symm ▸ i.isLt
      let r : ↥(live n n A) := ⟨⟨j,l⟩,(live_iff _).mpr m⟩
      exact t ⟨r,Fin.ext h⟩
    rw [back_miss n n A.1 _ z] at g
    exact (Nat.lt_irrefl _ g)
  · rintro ⟨r,rfl⟩
    have u := (eliminate_spec (le_refl n) n X).2
    change back n n A.1 (A.1 r.val.val) < n
    rw [u.back_hit r.val.isLt ((live_iff _).mp r.property)]
    exact r.val.isLt

theorem pivots [DecidableEq F] (n : ℕ) (X : Grid F) (v : Mem Bool)
    (alt : Alt (block n n X)) :
    Pivots (block n n X) (ids n v) (ids n (pivotMask n (mask n X v))) := by
  let Y := mask n X v
  let a := Profile.pivot n n (eliminate n n n Y)
  have t := Profile.eliminate_tiers (fun _ : Fin n => (0:ℕ)) (fun _ _ _ => le_rfl) n Y
  have u : Function.Injective a := Function.Injective.of_comp t.independent.injective
  have ind : LinearIndepOn F (block n n Y).col (Set.range a) :=
    (linearIndepOn_range_iff u _).mpr t.independent
  rw [show block n n Y = _ from mask_eq n X v] at ind
  constructor
  · exact alt
  · intro j hj
    have y : j ∈ Set.range a := (pivot_mem n Y) ▸ (show j ∈ (ids n (pivotMask n Y) : Set _) from hj)
    by_contra n
    have nz := ind.ne_zero y
    apply nz
    ext i
    simp only [col_apply,square,Matrix.of_apply,n,and_false,ite_false,Pi.zero_apply]
  · rw [pivot_mem]
    exact ind
  · intro j
    rw [pivot_mem,← mask_eq]
    refine above_le ?_ (t.expand (y := j) le_rfl)
    intro r _
    exact Submodule.subset_span ⟨a r,⟨r,rfl⟩,rfl⟩

def extendBlock (n : ℕ) (X : Grid F) (p : Mem Bool) :=
  rectangle n n (fun i j => if p i then X i j else if i = j then 1 else 0)

def rightBlock (n : ℕ) (X : Grid F) (p : Mem Bool) :=
  rectangle n n (fun i j => if p i then X i j else 0)

def correction (n : ℕ) (X : Grid F) :=
  rectangle n n (fun i j => (if i = j then 1 else 0) - X i j)

def solver [DecidableEq F] (n : ℕ) (X : Grid F) (p : Mem Bool) :=
  correction n (Normalize.run n n (extendBlock n X p) (rightBlock n X p)).2

theorem solver_eq [DecidableEq F] {n : ℕ} {X : Grid F} {p : Mem Bool}
    {c : Finset (Fin n)} (h : Pivots (block n n X) c (ids n p)) :
    block n n (solver n X p) = lift (block n n X) (ids n p) := by
  have a : block n n (extendBlock n X p) = filled (block n n X) (ids n p) := by
    ext i j
    simp [extendBlock,filled,block,Fin.val_inj]
  have b : block n n (rightBlock n X p) = keep (block n n X) (ids n p) := by
    ext i j
    simp [rightBlock,keep,block]
  have e (Y : Grid F) : block n n (correction n Y) = 1 - block n n Y := by
    ext i j
    simp [correction,block,Matrix.one_apply,Fin.val_inj]
  have g : Regular (block n n (extendBlock n X p)) := by rw [a]; exact h.regular
  unfold solver
  rw [e,Normalize.product _ _ _ _ g,a,b]
  rfl

end NR15.Tier.Stream
