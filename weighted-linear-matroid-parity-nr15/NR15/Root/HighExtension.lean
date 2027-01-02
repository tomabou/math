import NR15.Root.HighSignal

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

/-- Separation of the live endpoints measured against their old price space. -/
structure Spacing {I J K : Type} (d : Gap I) (place : J → I) (site : J → K)
    (grant : K → ℕ) (next : Gap J) : Prop where
  same : ∀ x y, site x = site y → next.val x y = 0
  enough : ∀ x y, site x ≠ site y →
    next.val x y + grant (site x) + grant (site y) ≤ d.val (place x) (place y)

namespace Spacing
variable {I J K : Type} {d : Gap I} {place : J → I} {site : J → K} {grant : K → ℕ}
    {next : Gap J} {i j : I} {x y k : J} {m : ℕ} {w : ℤ}

theorem barrier (q : Spacing d place site grant next) : Barrier d place site grant := by
  constructor
  intro x y h
  have := q.enough _ _ h
  have := next.nn x y
  omega

variable [Fintype J] [Nonempty J]

def ray (d : Gap I) (place : J → I) (site : J → K) (grant : K → ℕ)
    (next : Gap J) (k : J) (i : I) (x : J) :=
  next.val k x + max 0 (d.val (place x) i - grant (site x))

def chart (d : Gap I) (place : J → I) (site : J → K) (grant : K → ℕ)
    (next : Gap J) (k : J) (i : I) :=
  ⨅ x, ray d place site grant next k i x

local notation "V" => chart d place site grant next

theorem below (i : I) (k x : J) :
    V k i ≤ next.val k x + max 0 (d.val (place x) i - grant (site x)) :=
  ciInf_le (Set.finite_range _).bddBelow x

theorem lower (h : ∀ x, w ≤ next.val k x + max 0 (d.val (place x) i - grant (site x))) :
    w ≤ V k i := le_ciInf h

theorem ordinary (i j : I) (k : J) : V k i - V k j ≤ d.val i j := by
  rw [sub_le_comm]
  apply lower
  intro x
  have b := below (next:=next) (site:=site) (place:=place) (grant:=grant) (d:=d) i k x
  have := d.tri (place x) j i
  have := d.nn i j
  have := d.symm i j
  omega

variable (q : Spacing d place site grant next)
include q

theorem incoming (a : d.val (place x) i + m ≤ grant (site x)) (j : I) (k : J)
    (l : (m:ℤ) ≤ w) (e : d.val i j ≤ w) :
    |next.val k x - V k j| + m ≤ w := by
  have u : next.val k x + m - w ≤ V k j := by
    apply lower
    intro y
    have t := next.tri k y x
    by_cases z : site x = site y
    · rw [q.same y x z.symm] at t;omega
    have s := q.enough _ _ z
    have h := d.tri (place x) i (place y)
    have h' := d.tri i j (place y)
    rw [d.symm j (place y)] at h'
    rw [next.symm y x] at t
    omega
  have b := below (next:=next) (site:=site) (place:=place) (grant:=grant) (d:=d) j k x
  have z := d.tri (place x) i j
  rw [abs_eq_max_neg]
  omega

theorem locate (a : d.val (place x) i ≤ grant (site x)) (k : J) :
    V k i = next.val k x := by
  have u := q.incoming (x:=x) (m:=0) (i:=i) (by simpa using a) i k
    (w:=0) (by simp) (d.self i).le
  simp only [abs_eq_max_neg] at u
  omega

theorem home (x k : J) : V k (place x) = next.val k x :=
  q.locate (by rw [d.self];simp) k

end Spacing
end NR15.Root.High
