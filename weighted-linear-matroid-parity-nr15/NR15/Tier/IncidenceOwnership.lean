import NR15.Tier.OddCount

/-! Recognition of the old endpoints and the exceptional cycle
having a single column-side owner. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Incidence.Geometry
open Finset
variable {C E I : Type} [Fintype C] [Fintype E] [DecidableEq C] [DecidableEq E]
  {edges : C → Finset E} (g : Geometry edges I) (cy : Cycle edges)

def Fits (c : C) (x : I → Bool) :=
  ∀ e ∈ edges c, ∀ i, i ∉ g.block c → x i = g.bit c e i

include cy in
theorem contact_of_equal {c : C} {e : E} {a : Bool} (h : g.Fits c (g.pat e a)) :
    e ∈ edges c ∧ a = g.owner c e := by
  obtain ⟨f,t,q⟩ := g.witness cy c e a
  have r : g.pat e a = g.pat f (g.owner c f) := by
    funext i
    by_cases m : i ∈ g.block c
    · exact q i m
    exact h f t i m
  have v := g.uniq e f a _ r
  subst f
  exact ⟨t,by_contradiction fun n => g.opposing c e _ _ n (congrFun r _)⟩

include cy in
theorem contact_of_other {c d : C} {x : I → Bool} (n : d ≠ c) (h : g.Fits c x) (k : g.Fits d x) :
    ∃ e ∈ edges c, x = g.pat e (g.owner c e) := by
  obtain ⟨f,t,_⟩ := g.get_anchor d false
  obtain ⟨e,w,l⟩ := g.witness cy c f (g.owner d f)
  refine ⟨e,w,?_⟩
  funext i
  by_cases m : i ∈ g.block c
  · exact (k f t i (Set.disjoint_left.mp (g.sep c d (Ne.symm n)) m)).trans (l i m)
  exact h e w i m

omit [Fintype C] [Fintype E] [DecidableEq C] [DecidableEq E] in
theorem cost_ge (c : C) (e : E) (u : e ∈ edges c) (h : g.owner c e = true) :
    1 ≤ g.colCost c := by
  have m := single_le_sum (f:=fun e => (g.owner c e).toNat) (fun _ _ => Nat.zero_le _) u
  rw [h] at m
  exact m

include cy in
theorem single_col (one : g.totalCost = 1) (c : C) (e : E) :
    ∃ f ∈ edges c, g.owner c f = false ∧
      ∀ i ∈ g.block c, g.pat e false i = g.bit c f i := by
  by_cases q : g.colCost c = 0
  · obtain ⟨f,m,v⟩ := g.witness cy c e false
    refine ⟨f,m,?_,v⟩
    cases h : g.owner c f
    · rfl
    have := g.cost_ge c f m h
    omega
  have l : g.colCost c ≤ 1 := by
    rw [← one]
    exact single_le_sum (f:=g.colCost) (fun _ _ => Nat.zero_le _) (mem_univ c)
  have row (d : C) (n : d ≠ c) (i : E) (m : i ∈ edges d) : g.owner d i = false := by
    cases u : g.owner d i
    · rfl
    have y := g.cost_ge _ _ m u
    have b := sum_le_sum_of_subset (subset_univ ({d,c} : Finset C)) (f:=g.colCost)
    rw [sum_pair n] at b
    change g.colCost d + g.colCost c ≤ g.totalCost at b
    omega
  have picks : ∃ f ∈ edges c, g.owner c f = false := by
    obtain ⟨i,j,m,n⟩ := card_eq_two.mp (cy.rows c)
    rw [colCost,n,sum_pair m] at l
    cases h : g.owner c i
    · exact ⟨i,by simp [n],h⟩
    cases u : g.owner c j
    · exact ⟨j,by simp [n],u⟩
    simp [h,u] at l
  obtain ⟨f,m,z⟩ := picks
  refine ⟨f,m,z,g.on_block cy c e f false (g.owner c f) ?_⟩
  rw [z]
  apply g.separation.connected cy c (fun i => g.pat i false (g.anchor c)) _ e f
  intro d n i r j s
  have t := g.agree d i r j s (g.anchor c)
    (Set.disjoint_left.mp (g.sep c d (Ne.symm n)) (g.inside c))
  rwa [row _ n _ r,row _ n _ s] at t

end NR15.Tier.Incidence.Geometry
