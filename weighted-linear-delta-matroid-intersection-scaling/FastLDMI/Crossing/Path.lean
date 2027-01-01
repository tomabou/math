import FastLDMI.Crossing.Move

open Finset Matrix LDMI Sum
open scoped Matrix
namespace FastLDMI.Crossing
open Numeric.Entry Numeric.Entry.Cone Arbor Unroll
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {k : ℕ}
  {P : Input V K} {U Z : Finset V} {s : Fin k → Event V K}
  {a b : Fin k} {i j x y : V} {n : Fin (k+1)}

variable (w : Path P U s) {A : Finset (Fin k)}

theorem consecutive (f : change s a i x ≠ 0) (d : shift w a.val x j ≠ 0) :
    linked s A (inl (a,i)) (inr j) ↔ linked s A (inl (a,i)) (site a.castSucc x) ∧
        linked s A (site a.castSucc x) (inr j) := by
  refine ⟨fun p => ?_,fun h => trans h.1 h.2⟩
  have b : (w.x a.castSucc.val).m x = (w.x a.castSucc.val).m j :=
    block w _ a.isLt.le d
  have z : (w.x a.succ.val).m i = (w.x a.succ.val).m j :=
    (post w f).trans (w.later b (by simp) a.isLt)
  have h : linked s A (site a.castSucc x) (inr j) := by
    apply linked_iff.mpr
    intro c r
    have k := (linked_iff.mp p) c r
    rw [← site_succ] at k
    change high a.succ i ∈ side s c ↔ leaf j ∈ side s c at k
    rw [track w z,leaf_side] at k
    change high a.castSucc x ∈ side s c ↔ leaf j ∈ side s c
    rw [track w b,leaf_side]
    exact ⟨And.right,fun d => ⟨(show a.castSucc < a.succ from Fin.castSucc_lt_succ).le.trans ((k.mpr d).1),d⟩⟩
  exact ⟨trans p (symm h),h⟩

open scoped Classical

def coord (A : Finset (Fin k)) (j : V) (u : Site k V) :=
  if linked s A u (inr j) then shift w (time u).val (label u) j else 0

theorem coord_site (j : V) (n : Fin (k+1)) (x : V) :
    coord w A j (site n x) = if linked s A (site n x) (inr j) then shift w n.val x j else 0 :=
  by simp only [coord,time_site,label_site]

theorem step_term (a : Fin k) (i j x : V) :
    maskedRow s A (source s) (a,i) (site a.castSucc x) * coord w A j (site a.castSucc x) =
      if linked s A (inl (a,i)) (inr j) then change s a i x * shift w a.val x j else 0 := by
  rw [maskedRow,source_site,if_pos rfl,coord_site]
  by_cases f : change s a i x = 0
  · simp [f]
  by_cases d : shift w a.val x j = 0
  · simp [d]
  rw [consecutive w f d]
  split_ifs <;> simp_all only [Fin.val_castSucc,zero_mul,mul_zero,and_self,not_true_eq_false,and_false,false_and] <;> tauto

theorem lifted (p : Alt P.mat) (A : Finset (Fin k)) :
    Lift (maskedRow s A (source s)) (coord w A) := by
  refine ⟨source_tri ..,fun i j => ?_,?_⟩
  · rw [coord,time,label,Fin.val_zero,first w p,one_apply]
    by_cases d : i = j
    · subst j
      rw [if_pos (show linked s A (inr i) (inr i) from fun _ _ => Iff.rfl)]
      simp [LDMI.basis]
    simp [LDMI.basis,d,Ne.symm d]
  rintro j ⟨a,i⟩
  rw [high_sum,sum_eq_single a.castSucc]
  · simp only [step_term]
    simp only [coord,time,label,Fin.val_succ,next w,Matrix.mul_apply]
    split <;> simp
  · intro n _ ne; simp [maskedRow,source_site,ne]
  · simp

end
end FastLDMI.Crossing
