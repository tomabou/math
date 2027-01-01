import FastLDMI.OrderTape.Interval
import FastLDMI.Response.Contact

/-! # Index order and the interval predicate -/
open LDMI Finset
namespace FastLDMI.OrderTape
open Arbor Unroll TimeSplit Response
variable {V K : Type} [DecidableEq V] {l : List V} {C : Finset V}
  {a b c : ℕ}

omit [DecidableEq V] in
theorem one (h : a < l.length) : List.Sublist [l[a]] l := by
  induction l generalizing a with
  | nil => simp at h
  | cons i l ih =>
    cases a with
    | zero => exact List.Sublist.cons₂ _ (List.nil_sublist _)
    | succ a => exact List.Sublist.cons _ (ih (a:=a) (by simpa using h))

omit [DecidableEq V] in
theorem two (p : a < b) (h : b < l.length) :
    List.Sublist [l[a]'(p.trans h),l[b]] l := by
  induction l generalizing a b with
  | nil => simp at h
  | cons i l ih =>
    cases b with
    | zero => omega
    | succ b =>
      have v : b < l.length := Nat.lt_of_succ_lt_succ h
      cases a with
      | zero => exact List.Sublist.cons₂ _ (one v)
      | succ a => exact List.Sublist.cons _ (ih (Nat.lt_of_succ_lt_succ p) v)

omit [DecidableEq V] in
theorem three (p : a < b) (q : b < c) (h : c < l.length) :
    List.Sublist [l[a]'(p.trans (q.trans h)),l[b]'(q.trans h),l[c]] l := by
  induction l generalizing a b c with
  | nil => simp at h
  | cons i l ih =>
    cases c with
    | zero => omega
    | succ c =>
      have v : c < l.length := Nat.lt_of_succ_lt_succ h
      cases b with
      | zero => omega
      | succ b =>
        have w := Nat.lt_of_succ_lt_succ q
        cases a with
        | zero => exact List.Sublist.cons₂ _ (two w v)
        | succ a => exact List.Sublist.cons _ (ih (Nat.lt_of_succ_lt_succ p) w v)

omit [DecidableEq V] in
theorem Interval.atIndex (p : Interval l C) {i j k : Fin l.length}
    (u : i ≤ j) (v : j ≤ k) (a : l.get i ∈ C) (b : l.get k ∈ C) : l.get j ∈ C := by
  rcases u.eq_or_lt with rfl|x
  · exact a
  rcases v.eq_or_lt with rfl|y
  · exact b
  exact p _ _ _ (three x y k.isLt) a b

variable {n k : ℕ} {s : Fin k → Event V K}

theorem intervals (e : V ≃ Fin n) (r : l.length = n)
    (t : ∀ j : Fin n, e.symm j = l.get (Fin.cast r.symm j))
    (h : ∀ i, Interval l (s i).scope) : (limits e s).Convex := by
  intro i a b c x y p q
  simp only [limits_at,t] at p q ⊢
  exact (h i).atIndex x y p q

end FastLDMI.OrderTape
