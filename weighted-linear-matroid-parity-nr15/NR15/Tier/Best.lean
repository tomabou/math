import NR15.Tier.Supplement
import NR15.Tier.Slope

/-! At a safe branch every nonempty side vacuum vanishes. Hence the
best nonzero coefficient can be found by just reading the side book. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier
open Module Submodule
variable {F M B J : Type} [Field F] [AddCommGroup M] [Module F M]
  {u : J → M} {r : J → ℤ} {l : B → J}

theorem Tiers.success (basis : Tiers F u r l)
    {j : J} (f : Dual F M) (nz : f (u j) ≠ 0) :
    ∃ i, f (u (l i)) ≠ 0 ∧ r j ≤ r (l i) := by
  by_contra! h
  apply nz
  apply (show above F (u ∘ l) (r ∘ l) (r j) ≤ LinearMap.ker f from ?_)
    (basis.expand (y := j) le_rfl)
  exact above_le fun i hi => by
    rw [LinearMap.mem_ker]
    exact by_contra fun e => (h i e).not_ge hi

namespace Tree.Heavy
open NR53 NR53.Wedge NR53.Wedge.Recover NR53.Skew NR15.Root.Tags
variable {I C H L : Type} [DecidableEq I]
  {o : C → H} {stem : H → I} {v : C → I → F}
  {A : Form F (I → F)} {d : Dual F (I → F)} {h : I}
  {w : C → ℤ} {t : B → Choice o} {x : B → I → F}
  {best : Set (Choice o)}

def success (A : Form F (I → F)) (d : Dual F (I → F)) (h : I)
    (x : B → I → F) : Option B → F
  | none => d (axis F h)
  | some i => A.val (axis F h) (x i)

def extendSide (t : B → Choice o) : Option B → Choice o
  | none => choices o
  | some i => t i

theorem blank : product (letter o stem v) (choices o) = 1 := by
  simp [product,choices]

theorem blank_zero :
    responseOn A d (letter o stem v) (choices o) = 0 := by
  rw [responseOn,Function.comp_apply,blank]
  simp [test,response]

def cleared (A : Form F (I → F)) (o : C → H)
    (stem : H → I) (v : C → I → F) :=
  ∀ i : Choice o, i ≠ choices o → vac (A.C (product (letter o stem v) i)) = 0

theorem side_dom
    (safe : cleared A o stem v)
    (basis : Tiers F (responseOn A d (letter o stem v)) (amount w) t)
    (scale : ∀ i, ∃ c : F, c ≠ 0 ∧ x i = c • responseOn A d (letter o stem v) (t i))
    (winner : ∀ i, success A d h x i ≠ 0 → ∃ j, extendSide t j ∈ best ∧
      success A d h x j ≠ 0 ∧ amount w (extendSide t i) ≤ amount w (extendSide t j)) :
    Dominates (slope A d h ∘ product (o := o) (letter o stem v)) (amount w) best := by
  have eq (j : Choice o) (ne : j ≠ choices o) :
      slope A d h (product (letter o stem v) j) =
      -A.val (axis F h) (responseOn A d (letter o stem v) j) := by
    rw [slope_eq,safe j ne,mul_zero,zero_sub]
    rfl
  have empty : slope A d h (product (letter o stem v) (choices o)) = d (axis F h) := by
    rw [slope_eq,blank]
    simp [test,response]
  have ok (i : Option B) : success A d h x i ≠ 0 ↔
      slope A d h (product (letter o stem v) (extendSide t i)) ≠ 0 := by
    cases i with
    | none => rw [extendSide,empty];rfl
    | some i =>
      have n : t i ≠ choices o := by
        intro e
        apply basis.independent.ne_zero i
        rw [Function.comp_apply,e,blank_zero]
      obtain ⟨c,cn,z⟩ := scale i
      rw [success,z,map_smul,smul_eq_mul,extendSide,eq _ n,neg_ne_zero]
      exact mul_ne_zero_iff_left cn
  have suff (i : Option B) (nz : success A d h x i ≠ 0) :
      ∃ j ∈ best, slope A d h (product (letter o stem v) j) ≠ 0 ∧
        amount w (extendSide t i) ≤ amount w j := by
    obtain ⟨j,m,n,p⟩ := winner i nz
    exact ⟨_,m,(ok _).mp n,p⟩
  intro j nz
  change slope A d h (product (letter o stem v) j) ≠ 0 at nz
  by_cases e : j = choices o
  · subst j
    exact suff none ((ok _).mpr nz)
  rw [eq _ e,neg_ne_zero] at nz
  obtain ⟨i,n,g⟩ := basis.success _ nz
  have p : success A d h x (some i) ≠ 0 := by
    obtain ⟨c,cn,z⟩ := scale i
    rw [success,z,map_smul,smul_eq_mul]
    exact mul_ne_zero cn n
  obtain ⟨j',m,z,g'⟩ := suff _ p
  exact ⟨_,m,z,g.trans g'⟩

end Tree.Heavy
end NR15.Tier
