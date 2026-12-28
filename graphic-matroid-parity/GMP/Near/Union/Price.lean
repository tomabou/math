import GMP.Near.Union.Step

/-!
# Scalar price for each depth-first action
-/

namespace GMP.Near.Union

open GMP.Cluster GMP.Cost

variable {E : Type} {W : World E} {c : Call} {p : Work} {u ptr : ℕ} {a : Cache}
    {s : Machine E} {e : E} {t : Buffer} {b : Backend E} {H C : ℕ}

theorem price_close (bound : HeaderBound b H) (hc : W.Legal c)
    (h : Running W c (close u::p) (state e a t ptr 0)) :
    Paid W c (H+C+23) (close u::p) (state e a t ptr 0)
      (step b W.g c (state e a t ptr 0)) := by
  obtain ⟨eq,cost⟩ := step_close (c := c) (g := W.g) (e := e) (a := a)
    (t := t) (p := ptr) bound h.stack.top.1
  unfold Paid
  rw [eq]
  exact ⟨h.retire hc,by simp only [drop,state] at cost ⊢; omega⟩

theorem price_skip (bound : HeaderBound b H)
    (h : Running W c (visit u::p) (state e a t ptr 0))
    (no : (decide (u = 0) || bypass b (e,tag W.g a c.1 u,c.2.2)) = true)
    (front : Frontier W c a p) :
    Paid W c (H+C+23) (visit u::p) (state e a t ptr 0)
      (step b W.g c (state e a t ptr 0)) := by
  obtain ⟨eq,cost⟩ := step_skip (t := t) (p := ptr) bound h.stack.top.1 no
  unfold Paid
  rw [eq]
  exact ⟨h.skip front,by simp only [drop,state] at cost ⊢; omega⟩

theorem price_test (bound : HeaderBound b H) (laws : Laws b W C) (hc : W.Legal c)
    (h : Running W c (visit u::p) (state e a t ptr 0)) :
    Paid W c (H+C+23) (visit u::p) (state e a t ptr 0)
      (step b W.g c (state e a t ptr 0)) := by
  by_cases null : u = 0
  · subst u
    exact price_skip bound h (by simp) h.frontier.zero
  have hu := h.frontier.nodes (visit u) (.head _) null
  have chk := skip_iff (e := e) (a := a) (u := u) laws h.valid hc.2.2 h.stored hc.1 hu
  by_cases blocked : Blocked W c.2.2 (tag W.g a c.1 u)
  · exact price_skip bound h (chk.mpr blocked) (h.frontier.blocked h.stored hc hu blocked)
  obtain ⟨eq,cost⟩ := step_visit (t := t) (p := ptr) bound h.stack.top.1 (mt chk.mp blocked)
  obtain ⟨ok,ans,time⟩ := laws.find e h.valid (c.1,u,c.2.2) ⟨hc.1,hu,hc.2.2⟩
  unfold Paid
  rw [eq]
  split
  next none =>
    rw [Result,ite_eq_left none] at ans
    refine ⟨h.descend ok ⟨hu,blocked,ans⟩,?_⟩
    simp only [Union.descend,state] at cost ⊢
    omega
  next nz =>
    refine ⟨h.hit ok hu _ nz ans,?_⟩
    simp only [hit,state] at cost ⊢
    omega

theorem price (bound : HeaderBound b H) (laws : Laws b W C) (hc : W.Legal c)
    (h : Running W c p s) (ne : p ≠ []) :
    Paid W c (H+C+23) p s (step b W.g c s) := by
  obtain ⟨⟨⟨e,a⟩,t⟩,ptr,r⟩ := s
  have zero : r = 0 := h.zero
  subst r
  cases p with
  | nil => contradiction
  | cons x p =>
    obtain ⟨done,u⟩ := x
    cases done
    · exact price_test bound laws hc h
    exact price_close bound hc h

end GMP.Near.Union
