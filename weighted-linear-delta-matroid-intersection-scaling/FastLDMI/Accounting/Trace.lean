import FastLDMI.Accounting.Charging

/-!
  From physical traces at one price to the accounting object.
  Reports for different prices need only be tied by their budgets.
-/
namespace LDMI.Check
open Mask

variable {σ ρ : Type}

/-- Positive observation fee, an upper bound for the number of pairs,
and the physical lists of coordinates. -/
structure Data (σ ρ : Type) where
  pairs : List ρ
  terms : List σ
  covered : ∀ i, i ∈ pairs
  ceiling : Nat
  bound : pairs.length ≤ ceiling
  charge : Nat
  raise : 0 < charge
  M : Nat
  large : 0 < M

def Data.next (D : Data σ ρ) (S : State σ ρ)
    (t : Mask σ) (d : Mask ρ) := S.advance D.pairs t d D.charge

/-- Every successful support is maximal for its chosen terminal set.
Below the cap we also use the exhaustion property of the permitted table.
The budget is deliberately rounded down to M times the integer root.
The cuts can only be more permissive in the actual algorithm. -/
inductive Trace (D : Data σ ρ) : State σ ρ → Cap → Report → Prop
  | leave (S c) : Trace D S c (stop 0)
  | fail (S c) : Trace D S c (lastTry c)
  | full {S : State σ ρ} {c : Cap} {t d tail}
      (maximal : S.maximalAt t d) (inc : active t)
      (gain : sz D.terms t = 2*c.goal)
      (more : Trace D (D.next S t d) c.up tail) :
      Trace D S c (addStep c (sz D.pairs d) c.goal tail)

  | short {S : State σ ρ} {c : Cap} {t d g tail}
      (maximal : S.maximalAt t d) (inc : active t)
      (gain : sz D.terms t = 2*g) (positive : 0 < g) (under : g < c.goal)
      (done : Exhausted S D.pairs t d (min D.ceiling (D.M*c.root)))
      (more : Trace D (D.next S t d) start tail) :
      Trace D S c (addStep c (sz D.pairs d) g tail)

variable {D : Data σ ρ} {S : State σ ρ} {c : Cap} {r : Report}

theorem Trace.front (tr : Trace D S c r) :
    r = stop 0 ∨ r = lastTry c ∨
    ∃ t d, S.tight t d ∧ active t ∧ r.first = sz D.pairs d := by
  cases tr with
  | leave => exact Or.inl rfl
  | fail => exact Or.inr (Or.inl rfl)
  | full m i | short m i => exact Or.inr (Or.inr ⟨_,_,m.1,i,rfl⟩)

theorem Trace.schedule (tr : Trace D S c r) : Schedule D.M c r := by
  induction tr with
  | leave => exact .empty _
  | fail => exact .fail _
  | full _ _ _ _ ih => exact .full _ ih
  | short _ _ _ _ _ done tail ih =>
    rcases tail.front with ht | ht | ⟨u,e,next,inc,k⟩
    · rw [ht]
      exact .finish _ _ 0 (by decide)
    · rw [ht]
      exact .finish _ _ 1 (by decide)
    · refine .reset _ _ ?_ ih
      rw [k]
      exact Nat.le_of_lt (reset_unclipped D.covered D.raise done D.bound next inc)


theorem Mask.sz_disjoint {α : Type} (L : List α) {x y : Mask α}
    (h : disj x y) : sz L (join x y) = sz L x + sz L y := by
  unfold sz
  induction L with
  | nil => simp
  | cons i L ih =>
    specialize h i
    cases hx : x i <;> cases hy : y i <;>
      simp [join,hx,hy] at h ih ⊢ <;> omega

theorem Mask.sz_empty {α : Type} (L : List α) : sz L empty = 0 := by
  simp [sz,empty]

/-- The entire trace composes to one price-tight support, with no loss
of pair counts or terminal counts. -/
theorem Trace.compose (tr : Trace D S c r) (base : S.tight empty empty) :
    ∃ t d, S.tight t d ∧ sz D.terms t = 2*r.gains ∧ sz D.pairs d = r.flips := by
  induction tr with
  | leave | fail =>
    exact ⟨_,_,base,by simp [stop,lastTry,sz_empty],by simp [stop,lastTry,sz_empty]⟩
  | @full S c t d tail m _ gain _ ih
  | @short S c t d _ tail m _ gain _ _ _ _ ih =>
    have h0 : (D.next S t d).tight empty empty := by
      have ht : toggle d empty = d := by funext i; simp [toggle,empty]
      have hd : fee D.pairs d empty = 0 := by
        simp [fee,sz,empty]
      have hj : disj t empty := by intro i _; rfl
      simpa [Data.next,State.tight,State.advance,join_empty,ht,hd,hj] using m.1

    obtain ⟨u,e,next,hu,he⟩ := ih h0
    obtain ⟨ht,hd,h⟩ := combined D.covered D.raise next
    refine ⟨_,_,h,?_,?_⟩
    · rw [sz_disjoint _ ht,gain,hu]
      simp only [addStep]
      omega
    · rw [sz_disjoint _ hd,he]
      rfl

theorem Trace.conservation (tr : Trace D S c r) (base : S.tight empty empty) :
    2*r.gains ≤ D.terms.length ∧ r.flips ≤ D.pairs.length := by
  obtain ⟨_,_,_,ht,hd⟩ := tr.compose base
  rw [← ht,← hd]
  exact ⟨List.length_filter_le _ _,List.length_filter_le _ _⟩

end LDMI.Check

