import GMP.Time.Search.MiniExtend
import GMP.Time.Search.MiniSeal

/-!
# Every old-position prefix is represented by the prepass outputs
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

namespace Local

namespace Phase

variable {s t : Phase} {b : System} {l : List Signal}

theorem History.output (h : History b s l t) (g : b.Ranked) (u : s.Timely b)
    (e : Equivalence s.equiv) : Output b s.equiv l t.equiv := by
  induction h with
  | @halt v stop =>
    apply Output.stop e
    intro i a j d p q
    by_contra n
    exact u.complete g stop ⟨_,a,_,d,⟨p,n⟩,q⟩
  | next head _ ih =>
    cases head with
    | @issue x y a d f =>
      exact (ih (u.reserve x y) e).issuance _ ⟨a,d,f.1.1.1.1,rfl,by simp⟩
    | @merge x y c a d f =>
      exact (ih (u.join x y) (joinR.equiv e x y)).prepend e a d (u.first g c a d f)

theorem History.timely (h : History b s l t) (u : s.Timely b) : t.Timely b ∧ t.done b := by
  induction h with
  | halt stop => exact ⟨u,stop⟩
  | next head _ ih =>
    cases head with
    | issue => exact ih (u.reserve _ _)
    | merge => exact ih (u.join _ _)

theorem History.quiet (h : History b s l t) (clock : b.day = 0)
    (clear : ∀ i j, ¬ s.due i j) :
    t.equiv = s.equiv ∧ (∀ i j, ¬ t.due i j) ∧ ∀ p ∈ l, p.1 = false := by
  induction h with
  | halt => exact ⟨rfl,clear,by simp⟩
  | @next u _ _ _ _ head _ ih =>
    cases head with
    | @issue x y _ _ f =>
      have pos := b.positive f.1.1.1.1
      have ne : b.date x y ≠ b.day := by omega
      have none : ∀ i j, ¬ (u.reserve b x y).due i j := by
        simpa only [reserve,ite_eq_right ne] using clear
      obtain ⟨eq,m,q⟩ := ih none
      refine ⟨eq,m,?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl|r
      · rfl
      exact q _ r
    | merge _ _ _ f => exact (clear _ _ f.1.1.2).elim

theorem History.included (h : History b s l t) : Included s.issued t.issued := by
  induction h with
  | halt => exact .refl _
  | next head _ ih =>
    cases head with
    | issue => exact fun _ _ p => ih _ _ (.inl p)
    | merge => exact ih

theorem History.log (h : History b s l t) (x y : ℕ) :
    t.issued x y ↔ s.issued x y ∨ (false,b.date x y,x,y) ∈ l := by
  induction h with
  | halt => simp
  | next head _ ih =>
    cases head with
    | @issue i j _ _ _ =>
      rw [ih,List.mem_cons]
      simp only [reserve,stampR,Prod.mk.injEq,true_and,or_assoc]
      refine or_congr Iff.rfl (or_congr ?_ Iff.rfl)
      exact ⟨fun ⟨a,d⟩ => ⟨by rw [a,d],a,d⟩,fun q => q.2⟩
    | merge => simpa only [join,List.mem_cons,Prod.mk.injEq,Bool.false_eq_true,false_and,
        false_or] using ih

end Phase

end Local

end GMP.Search.Mini

