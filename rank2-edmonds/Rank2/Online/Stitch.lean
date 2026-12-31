import Rank2.Online.Split

/-! A merge pass. It visits every input cell once, even when a list is
already exhausted. Thus the exact charge does not depend on a chosen
representative of a finite set. -/
set_option autoImplicit false
namespace Rank2.Online
open Address
variable {I : Type}

theorem bisect_steps (xs ys : List I) (h : ys.length ≤ xs.length) :
    (bisect xs ys).work = 16*(ys.length/2)+8 := by
  induction ys using List.twoStepInduction generalizing xs with
  | nil => simp [bisect,Run.step]
  | singleton => simp [bisect,Run.step]
  | cons_cons i j ys ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      simp only [List.length_cons] at h
      simp only [bisect,List.length_cons,ih xs (by omega)]
      omega

variable [Address I]

def beforeB (x y : I) := decide (before x y)

def stitch (l r : List I) : Run (List I) :=
  match l,r with
  | [],[] => .step [] 8
  | [],j::ys =>
    let t := stitch [] ys
    ⟨j::t.val,24+t.work,t.peak⟩
  | i::xs,[] =>
    let t := stitch xs []
    ⟨i::t.val,24+t.work,t.peak⟩
  | i::xs,j::ys =>
    if beforeB i j then
      let t := stitch xs (j::ys)
      ⟨i::t.val,24+t.work,t.peak⟩
    else
      let t := stitch (i::xs) ys
      ⟨j::t.val,24+t.work,t.peak⟩
termination_by l.length + r.length

theorem stitch_ok (l r : List I) :
    (stitch l r).val = l.merge r beforeB ∧
    (stitch l r).work = 24*(l.length+r.length)+8 ∧
    (stitch l r).peak=0 := by
  induction l generalizing r with
  | nil =>
    induction r with
    | nil => simp [stitch,Run.step]
    | cons j ys ih =>
      simp only [stitch,List.nil_merge,List.length_cons,List.length_nil] at ih ⊢
      exact ⟨congrArg (j::·) ih.1,by omega,ih.2.2⟩
  | cons i xs ih =>
    induction r with
    | nil =>
      have h := ih []
      simp only [List.merge_right,List.length_nil] at h
      rw [stitch,List.merge_right,List.length_cons,List.length_nil]
      exact ⟨congrArg (i::·) h.1,by dsimp only;omega,h.2.2⟩
    | cons j ys hk =>
      have h := ih (j::ys)
      rw [stitch,List.merge]
      simp only [List.length_cons] at h hk ⊢
      split
      · exact ⟨congrArg (i::·) h.1,by dsimp only;omega,h.2.2⟩
      exact ⟨congrArg (j::·) hk.1,by dsimp only;omega,hk.2.2⟩

theorem stitch_sorted (l r : List I) (hl : l.Pairwise before) (hr : r.Pairwise before) :
    (stitch l r).val.Pairwise before := by
  have ht : ∀ x y z : I, beforeB x y = true → beforeB y z = true → beforeB x z = true := by
    simp only [beforeB,decide_eq_true_iff]
    unfold before
    exact fun _ _ _ => Nat.le_trans
  have hc : ∀ x y : I, (beforeB x y || beforeB y x) = true := by
    simp only [beforeB,Bool.or_eq_true,decide_eq_true_iff]
    unfold before
    exact fun _ _ => Nat.le_total _ _
  rw [(stitch_ok l r).1]
  simpa only [beforeB,decide_eq_true_iff] using List.pairwise_merge ht hc l r
    (by simpa only [beforeB,decide_eq_true_iff] using hl)
    (by simpa only [beforeB,decide_eq_true_iff] using hr)

end Rank2.Online
