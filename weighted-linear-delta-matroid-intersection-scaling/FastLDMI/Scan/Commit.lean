import FastLDMI.Scan.Stamp
import FastLDMI.Scan.Collision
import FastLDMI.Scan.Reform

/-!
# Confirming a column when there is no external collision

Skipped entries in the scan are all in the same provisional group.
For older columns the opposite orthogonality follows from alternation.
-/
open Matrix Finset
open scoped Matrix
namespace FastLDMI.Scan.State
open Star
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  {D : Data V K} {M : Model D} {s : State V K} {i j : V} {a : Option V}

theorem commit_fuel (x : s.waits D i) : (s.commit D i).fuel < s.fuel := by
  have lt : (s.commit D i).todo ⊂ s.todo := by
    constructor
    · intro j e
      have z := (mem_filter.mp e).2
      by_cases n : j = i
      · subst j; rw [stamp_new] at z; omega
      · rw [stamp_old n] at z
        exact mem_filter.mpr ⟨mem_univ _,z⟩
    · intro bad
      have z := (mem_filter.mp (bad (show i ∈ s.todo from mem_filter.mpr
        ⟨mem_univ _,x.1⟩))).2
      rw [stamp_new] at z
      omega
  exact fuel_shrink lt.1 Subset.rfl le_rfl (Or.inl lt)

namespace Valid
variable (h : s.Valid M) (x : s.waits D i) (free : ∀ a, ¬ s.clash D i a)
include h x

theorem same_parent (e : s.active j) : (s.commit D i).parent j = s.parent j :=
  first_old (h.awake e)

theorem same_born (e : s.active j) : (s.commit D i).born j = s.born j := by
  rw [born,h.same_parent x e,rank_old x.1 (h.prev e)]; rfl

theorem commit_shape : (s.commit D i).Shape D := by
  refine ⟨h.shape.fix,h.shape.star,h.shape.off,?_,h.shape.alone,?_⟩
  intro j pin
  have e : s.active j := by change s.mode j = _ at pin; simp [active,pin]
  rw [h.same_parent x e,row_old x.1 (h.prev e)]
  exact h.shape.pin pin
  intro j z
  change s.mode j ≠ .full at z
  by_cases n : j = i
  · subst j
    rcases x.2 with ⟨p,y⟩ | ⟨u,_⟩
    · have a := (h.shape.pin p).2
      rw [y] at a
      rw [show (s.commit D i).coeff i = s.ratio D i from if_pos rfl,ratio,a,zero_div]
    · exact (z u).elim
  · exact (show (s.commit D i).coeff j = s.coeff j from if_neg n).trans (h.shape.unmoved z)

theorem commit_later (q : 0 < (s.commit D i).stamp j) :
    (s.commit D i).stamp ((s.commit D i).side j) = 0 ∨
    (s.commit D i).stamp j < (s.commit D i).stamp ((s.commit D i).side j) := by
  by_cases n : j = i
  · subst j
    left
    have d := x.2.ne h.shape
    simp [commit,d,h.passive]
  · rw [stamp_old n] at q ⊢
    rw [show (s.commit D i).side j = s.side j from if_neg n]
    by_cases t : s.side j = i
    · rw [t,stamp_new]
      exact Or.inr (Nat.lt_succ_of_le (h.book.bound (some j)))
    · rw [stamp_old t]; exact h.later q

include free in
theorem commit_orth (q : 0 < (s.commit D i).stamp j) (y : (s.commit D i).known a)
    (out : (s.commit D i).outside j a) :
    (s.commit D i).row D a ⬝ᵥ (s.commit D i).vector j = 0 := by
  have z := x.1
  change s.outside j a at out
  by_cases n : j = i
  · subst j
    rw [vector_new]
    rcases split_known y with k|rfl
    · rw [row_old z k]
      by_contra bad
      exact free a ⟨k,out,bad⟩
    · exact (out rfl).elim
  rw [stamp_old n] at q
  rw [vector_old n]
  rcases split_known y with k|rfl
  · rw [row_old z k]
    exact h.orth q k out
  · rw [row,vector_new,dotProduct_comm,alternate h.facts.prop.alt,dotProduct_comm
        (s.trial D i),neg_eq_zero]
    by_contra bad
    exact free (some j) ⟨q,Ne.symm out,bad⟩

include free in
theorem commit : (s.commit D i).Valid M := by
  refine ⟨h.facts,h.book.commit x.1,h.commit_shape x,h.linked,h.live,
    fun q => seen_old (h.awake q),?_,?_,?_,h.commit_later x,?_,h.commit_orth x free⟩
  · intro j q
    by_cases n : j = i
    · subst j; exact x.2
    · rw [stamp_old n] at q
      exact h.eligible q
  · intro j q
    by_cases n : j = i
    · subst j
      rw [h.same_born x x.active,stamp_new]
      exact Nat.lt_succ_of_le (h.book.bound _)
    · rw [stamp_old n] at q ⊢
      rw [h.same_born x (h.eligible q).active]
      exact h.before q
  · intro j q
    by_cases n : j = i
    · subst j; rw [show (s.commit D i).side i = s.tag i from if_pos rfl]
      exact h.shape.fix _
    · rw [stamp_old n] at q
      rw [show (s.commit D i).side j = s.side j from if_neg n]
      exact h.local_col q
  · intro j q
    by_cases n : j = i
    · subst j; rw [vector_new]
      exact h.no_collision x.2 free
    · rw [stamp_old n] at q
      rw [vector_old n]
      exact h.sound q

end Valid
end FastLDMI.Scan.State
