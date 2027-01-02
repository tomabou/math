import NR15.Root.HighHalo

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

variable {I J K : Type}

/-- A tentative region for each moving site, before the sites with too much
mass have been excluded. -/
structure Signal (d : Gap I) (place : J → I) (site : J → K) (grant : K → ℕ)
    (score : I → ℕ) (tag : I → K) : Prop where
  lower : ∀ x, grant (site x) ≤ score (place x)
  find : ∀ i, 0 < score i → ∃ x, tag i = site x ∧ d.val (place x) i + score i ≤ grant (site x)

structure Barrier (d : Gap I) (place : J → I) (site : J → K) (grant : K → ℕ) : Prop where
  cut : ∀ x y, site x ≠ site y → (grant (site x) : ℤ) + grant (site y) ≤ d.val (place x) (place y)

structure Link (d : Gap I) (score : I → ℕ) (i j : I) (w : ℤ) : Prop where
  bound : d.val i j ≤ w
  left : (score i : ℤ) ≤ score j + w
  right : (score j : ℤ) ≤ score i + w

def cap {I K : Type} (tag : I → K) (keep : K → Prop) (s : I → ℕ) (i : I) :=
  if keep (tag i) then s i else 0

variable {d : Gap I} {place : J → I} {site : J → K} {grant : K → ℕ}
    {score : I → ℕ} {tag : I → K} {i j : I} {w : ℤ}

theorem Link.reverse (e : Link d score i j w) : Link d score j i w :=
  ⟨(d.symm j i).le.trans e.bound,e.right,e.left⟩

namespace Signal
variable (p : Signal d place site grant score tag) (b : Barrier d place site grant)
include p

theorem ceiling (i : I) : score i ≤ grant (tag i) := by
  by_cases h : 0 < score i
  · obtain ⟨x,u,v⟩ := p.find _ h
    rw [u]
    have := d.nn (place x) i
    omega
  omega

include b

theorem exact_tag (x : J) (e : 0 < score (place x)) : tag (place x) = site x := by
  obtain ⟨y,u,v⟩ := p.find _ e
  rw [u]
  by_contra n
  have := b.cut _ _ n
  omega

theorem exact_score (x : J) : score (place x) = grant (site x) := by
  refine le_antisymm ?_ (p.lower x)
  by_cases e : 0 < score (place x)
  · simpa only [p.exact_tag b x e] using p.ceiling (place x)
  omega

theorem outer (e : 0 < score i) (f : 0 < score j) (ne : tag i ≠ tag j) :
    (score i : ℤ) + score j ≤ d.val i j := by
  obtain ⟨x,eq,c⟩ := p.find _ e
  obtain ⟨y,eq',c'⟩ := p.find _ f
  rw [eq,eq'] at ne
  have u := b.cut _ _ ne
  have v := d.tri (place x) i (place y)
  have z := d.tri i j (place y)
  rw [d.symm j (place y)] at z
  omega

theorem trim (keep : K → Prop) :
    Signal d place site (cap id keep grant) (cap tag keep score) tag := by
  constructor
  · intro x
    simp only [cap,id]
    by_cases e : 0 < score (place x)
    · rw [p.exact_tag b _ e];split <;> first |exact p.lower x|omega
    have := p.lower x
    split_ifs <;> omega
  intro i e
  unfold cap at e
  split at e
  · rename_i h
    obtain ⟨x,u,v⟩ := p.find _ e
    exact ⟨x,u,by simpa only [cap,id,← u,ite_eq_left h] using v⟩
  omega

theorem restrict_le (keep : K → Prop) (e : Link d score i j w) :
    (cap tag keep score i : ℤ) ≤ cap tag keep score j + w := by
  have u := e.bound
  have v := e.left
  unfold cap
  by_cases y : keep (tag i)
  · by_cases t : keep (tag j)
    · rw [ite_eq_left t,ite_eq_left y];exact v
    rw [ite_eq_left y,ite_eq_right t]
    by_cases h : 0 < score i ∧ 0 < score j
    · have := p.outer b h.1 h.2 (by intro a;rw [a] at y;exact t y)
      omega
    have := d.nn i j;omega
  rw [ite_eq_right y]
  have := d.nn i j
  omega

theorem restrict (keep : K → Prop) (e : Link d score i j w) :
    Link d (cap tag keep score) i j w :=
  ⟨e.bound,p.restrict_le b keep e,p.restrict_le b keep e.reverse⟩
end Signal
end NR15.Root.High
