import NR15.Tier.Capacity
import NR15.Tier.Gather

/-!
A nonzero cofactor means that one extra leg completes an ordinary
basis. The criterion is phrased on the entire padded coordinate space,
so that removing a leg later does not require reindexing a matrix.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Exterior
open NR53.Wedge NR53.Skew Module Finset Active Incidence
variable {F R I C K V : Type} [Field F] [Fintype R] [Fintype I] [DecidableEq I]
  [Fintype C] [Fintype K] [DecidableEq K] [AddCommGroup V] [Module F V]

theorem extend_gather (A : K → V) (tag : C → K) (u : C → F) :
    extend A (gather F tag u) = extend (A ∘ tag) u := by
  change extend A (∑ i, u i • axis F (tag i)) = ∑ i, u i • A (tag i)
  rw [map_sum]
  simp

omit [Fintype I] [DecidableEq I] in
theorem basis_criterion [Nonempty C] (g : C → R → F) :
    Fintype.card C = Fintype.card R ∧ LinearIndependent F g ↔
    (∀ d : Dual F (R → F), (∀ i, d (g i) = 0) → d = 0) ∧
    ∀ y : C → F, extend g y = 0 → y = 0 := by
  constructor
  · rintro ⟨card,ind⟩
    constructor
    · intro d z
      have top := ind.span_eq_top_of_card_eq_finrank (by rw [finrank_pi,card])
      apply LinearMap.ker_eq_top.mp
      apply top_unique
      rw [← top]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact z i
    · exact fun y h => funext (Fintype.linearIndependent_iff.mp ind y h)
  · rintro ⟨r,c⟩
    have top : Submodule.span F (Set.range g) = ⊤ := by
      by_contra h
      obtain ⟨d,n,u⟩ := (Submodule.span F (Set.range g)).exists_le_ker_of_lt_top
        (lt_top_iff_ne_top.mpr h)
      exact n (r d (fun i => u (Submodule.subset_span ⟨i,rfl⟩)))
    have v : LinearIndependent F g := Fintype.linearIndependent_iff.mpr
      (fun y h i => congrFun (c y h) i)
    have e := linearIndependent_iff_card_eq_finrank_span.mp v
    rw [Set.finrank,top,finrank_top,finrank_pi] at e
    exact ⟨e,v⟩

variable (A : I × Bool → R → F) (s : Label I)

def Vanish (d : Dual F (R → F)) := ∀ i ∈ s, ∀ b, d (A (i,b)) = 0

def Sparse (s : Label I) (v : I × Bool → F) := ∀ i, i ∉ s → ∀ b, v (i,b) = 0

structure Frame (u : R → F) : Prop where
  dual : ∀ d : Dual F (R → F), Vanish A s d → d u = 0 → d = 0
  primal : ∀ (v : I × Bool → F), Sparse s v → ∀ t : F, t • u + extend A v = 0 →
    t = 0 ∧ v = 0

def localTag (s : Label I) (k : ↥s × Bool) : I × Bool := (k.1.val,k.2)

omit [DecidableEq I] [Fintype I] in
theorem local_inj : Function.Injective (localTag s) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (show b = c from congrArg Prod.snd h)

omit [DecidableEq I] [Fintype I] in
theorem local_range (i : I) (b : Bool) : (i,b) ∈ Set.range (localTag s) ↔ i ∈ s := by
  constructor
  · rintro ⟨⟨j,_⟩,e⟩
    exact (show j.val = i from congrArg Prod.fst e) ▸ j.property
  · exact fun h => ⟨(⟨i,h⟩,b),rfl⟩

omit [Fintype I] in
theorem local_sparse (v : ↥s × Bool → F) : Sparse s (gather F (localTag s) v) :=
  fun i n b => gather_miss (mt (local_range s i b).mp n) v

omit [Fintype I] in
theorem local_pull {v : I × Bool → F} (h : Sparse s v) : gather F (localTag s) (v ∘ localTag s) = v :=
  gather_pull (local_inj s) v (fun ⟨i,b⟩ n => h i (mt (local_range s i b).mpr n) b)

theorem row_frame (u : R → F) : row A s u ≠ 0 ↔ Frame A s u := by
  classical
  let g := fun i : Option (↥s × Bool) => Option.elim i u (chosen A s)
  have start : row A s u ≠ 0 ↔ Fintype.card (Option (↥s × Bool)) = Fintype.card R ∧
      LinearIndependent F g := by
    rw [row_ne,linearIndependent_option]
    simp only [Fintype.card_option,Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,
      show s.card * 2 = 2*s.card from Nat.mul_comm ..]
    rfl
  have apply_g (y : Option (↥s × Bool) → F) :
      extend g y = y none • u + extend A (gather F (localTag s) (y ∘ some)) := by
    rw [extend_gather]
    change ∑ i, y i • g i = _
    rw [Fintype.sum_option]
    rfl
  rw [start,basis_criterion]
  constructor
  · rintro ⟨left,right⟩
    constructor
    · intro d h z
      apply left
      rintro (_|⟨i,b⟩)
      · exact z
      · exact h i i.property b
    · intro v supp t eq
      let y := fun k : Option (↥s × Bool) => Option.elim k t (v ∘ localTag s)
      have yz : y = 0 := right y (by
        rw [apply_g,show y ∘ some = v ∘ localTag s from rfl,local_pull _ supp]
        exact eq)
      have d : v ∘ localTag s = 0 := funext (fun i => congrFun yz (some i))
      exact ⟨congrFun yz none,by rw [← local_pull _ supp,d,map_zero]⟩
  · intro h
    constructor
    · intro d z
      exact h.dual d (fun i hi b => z (some (⟨i,hi⟩,b))) (z none)
    · intro y e
      rw [apply_g] at e
      obtain ⟨l,q⟩ := h.primal _ (local_sparse s _) _ e
      ext k
      cases k with
      | none => exact l
      | some k =>
        exact (gather_tag (local_inj s) (y ∘ some) k).symm.trans
          (congrFun q (localTag s k))

end NR15.Tier.Exterior
