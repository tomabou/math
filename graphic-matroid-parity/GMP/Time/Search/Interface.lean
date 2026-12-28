import GMP.Time.Search.Methods

/-!
# One dispatch table for the four search clients
-/

namespace GMP.Search.Schedule.Plant.Working

open GMP.Cost GMP.Graphic UMP UMP.HI Ordered Ordered.Input GMP.Outer GMP.Time

variable {Z X Y : Type} {P : Plant Z X Y} {n m C : ℕ}
    {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
    (all : P.Working C G) (size : Compact n m)

include all size

theorem solves : Calls.Solves P.engine.service G (4*((C : ℝ)+23001)+83) := by
  refine Calls.Engine.solves size.npos size.mpos size.reduced (by positivity) ?_
  intro s hs
  obtain ⟨_,funded⟩ := all s hs
  exact ⟨funded.starts size⟩

omit all in
private theorem expand {x t : ℝ} {j : ℕ}
    (cost : x ≤ t * search n m j) (coeff : t ≤ coefficient C) :
    x ≤ coefficient C * search n m j :=
  cost.trans (mul_le_mul_of_nonneg_right coeff (zero_le_one.trans
    (one_search size.npos size.mpos _)))

theorem correct : Correct P.methods n m G (coefficient C) where
  probe k s range hs := by
    obtain ⟨input,flag,time⟩ := (all.solves size).probe range hs
    exact ⟨input,flag,expand size time (by unfold coefficient; linarith [Nat.cast_nonneg (α := ℝ) C])⟩
  next s hs := by
    obtain ⟨r,result,val,time⟩ := (all.solves size).terminal hs
    exact ⟨r,result,val,expand size time (by unfold coefficient; linarith [Nat.cast_nonneg (α := ℝ) C])⟩
  freeze k s hs := by
    obtain ⟨A,h⟩ := all s hs.feasible
    obtain ⟨t,done,_⟩ := GMP.Search.freeze hs
    have out := h.missed size done
    have bill := size.double out.cost (Nat.zero_le (limit n m C A.budget (k+1)))
    have short : (P.freezeRun (k,board G s)).2 ≤
        (4*C+54004)*m*width n + (k+1)*(8*A.budget+2614) := by
      simp only [freezeRun,Cost.bind,ret]
      omega
    exact ⟨out.input,expand size (size.span h.daily short) (by unfold coefficient; linarith),
      t,done,out.snapshot⟩
  both k s hs hit := by
    obtain ⟨_,h⟩ := all s hs.feasible
    obtain ⟨t,x,y,eq⟩ := date_of_hit hs hit
    obtain ⟨out,time⟩ := h.both size eq
    exact ⟨expand size time (by unfold coefficient; linarith),t,x,y,eq,out⟩

end GMP.Search.Schedule.Plant.Working
