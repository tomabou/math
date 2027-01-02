import NR15.Tier.Threshold
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
The equality response supplied by the last single-source movement is a
price block of the actual odd response.  Only the lower bound is needed
to show that its greedy labels are greedy on the whole vectors.  The
converse uses the all-tests property, only below the largest input cost.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier

open Set Submodule
variable {F Y I K : Type} [Field F] [LinearOrder K]
  {v : Y → I → F} {key : Y → K} {a : I → ℤ} {c : Y → ℤ}

def layer (F : Type) [Field F] (a : I → ℤ) (d : ℤ) : (I → F) →ₗ[F] I → F where
  toFun z i := if a i = d then z i else 0
  map_add' x y := by ext i; by_cases h : a i = d <;> simp [h]
  map_smul' t x := by ext i; by_cases h : a i = d <;> simp [h]

def equalPart (a : I → ℤ) (c : Y → ℤ) (v : Y → I → F) : Y → I → F :=
  fun y => layer F a (c y) (v y)

def Lower (a : I → ℤ) (c : Y → ℤ) (v : Y → I → F) : Prop :=
  ∀ y i, c y < a i → v y i = 0

def Hits [DecidableEq I] (a : I → ℤ) (c : Y → ℤ) (v : Y → I → F) : Prop :=
  ∀ i y, a i < c y → ∀ g : Module.Dual F (I → F), g (Pi.single i 1) ≠ 0 →
    ∃ x, c x ≤ a i ∧ g (v x) ≠ 0

theorem greedy_equalPart_subset (h : Lower a c v)
    (ord : ∀ x y, key x < key y → c x ≤ c y) :
    greedy F (equalPart a c v) key ⊆ greedy F v key := by
  intro y hy hn
  apply hy
  change layer F a (c y) (v y) ∈ _
  have aux : (before F v key y).map (layer F a (c y)) ≤
      before F (equalPart a c v) key y := by
    rw [before_map]
    apply before_le
    intro x hx
    rw [Function.comp_apply]
    rcases (ord x y hx).eq_or_lt with eq | lt
    · rw [← eq]
      exact mem_before F (equalPart a c v) hx
    · have ez : layer F a (c y) (v x) = 0 := by
        ext i
        by_cases e : a i = c y
        · simp [layer, e, h x i (e.symm ▸ lt)]
        · simp [layer, e]
      rw [ez]
      exact zero_mem _
  exact aux (mem_map_of_mem hn)

variable [DecidableEq I]

theorem Hits.axis_before (h : Hits a c v)
    (ord : ∀ x y, c x < c y → key x < key y)
    {i : I} {y : Y} (hi : a i < c y) :
    Pi.single i 1 ∈ before F v key y := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro g hg
  by_contra hn
  obtain ⟨x, hx, ht⟩ := h i y hi g hn
  exact ht ((mem_dualAnnihilator g).mp hg _ (mem_before F v (ord _ _ (hx.trans_lt hi))))

variable [Fintype I]

theorem Hits.diff_before (h : Hits a c v) (lo : Lower a c v)
    (ord : ∀ x y, c x < c y → key x < key y) (y : Y) :
    v y - equalPart a c v y ∈ before F v key y := by
  let z := v y - equalPart a c v y
  have e : ∑ i : I, z i • Pi.single i (1 : F) = z := by
    ext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji.symm]
    · simp
  change z ∈ _
  rw [← e]
  apply Submodule.sum_mem
  intro i _
  rcases lt_trichotomy (a i) (c y) with lt | eq | gt
  · exact smul_mem _ _ (h.axis_before ord lt)
  · simp [z, equalPart, layer, eq]
  · simp [z, equalPart, layer, gt.ne', lo y i gt]

theorem greedy_equalPart (inj : Function.Injective key) (lo : Lower a c v) (h : Hits a c v)
    (ord : ∀ x y, key x < key y → c x ≤ c y) :
    greedy F (equalPart a c v) key = greedy F v key := by
  apply Set.Subset.antisymm (greedy_equalPart_subset lo ord)
  have back : ∀ x y, c x < c y → key x < key y := by
    intro x y hx
    rcases lt_trichotomy (key x) (key y) with l | e | g
    · exact l
    · exact False.elim (hx.ne (congrArg c (inj e)))
    · exact False.elim ((ord y x g).not_gt hx)
  intro y hy hn
  apply hy
  have b : before F (equalPart a c v) key y ≤ before F v key y := by
    apply before_le
    intro x hx
    have le : before F v key x ≤ before F v key y :=
      before_le (fun _ lt => mem_before F v (lt.trans hx))
    have hd := le (h.diff_before lo back x)
    have hz := (before F v key y).sub_mem (mem_before F v hx) hd
    simpa using hz
  simpa using (before F v key y).add_mem (h.diff_before lo back y) (b hn)
end NR15.Tier
