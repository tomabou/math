import NR53.Steer
import NR53.TrimCost

/-! The scan pays for the decomposition once. Each subsequent
access to a velocity or a corrected coefficient has constant cost. -/
set_option autoImplicit false
namespace NR53.Front
variable {F X : Type} [Field F] [DecidableEq F] {z : X → MapData F} {i : X → ℕ}
  {I : Type*}

theorem steer_cost (x : I → Data F) :
    Paid F x (fun k => steer (x k)) (fun k => aspect (x k)) :=
  Paid.input.pair (scan_paid _ (fun _ => aspect_bound _) (fun _ => le_rfl))

theorem mark_cost (h : Fixed F z) (a : Fixed F i) :
    Fixed F (fun k => markAt (z k) (i k)) :=
  (lookup_cost h.fst h.snd a).fst.fst

theorem wide_at_cost (h : Fixed F z) (a : Fixed F i) :
    Fixed F (fun k => wideAt (z k) (i k)) :=
  (lookup_cost h.fst h.snd a).fst.snd.snd

theorem rate_cost (h : Fixed F z) (a : Fixed F i) :
    Fixed F (fun k => rateAt (z k) (i k)) :=
  .by_test ((lookup_cost h.fst h.snd a).fst.snd.fst.eq (.num 0)) (.int 0)
    ((wide_at_cost h a).branch
      (.by_test (a.eq (mark_cost h a)) (.int 1) (.int (-1)))
      (.by_test (a.eq (h.fst.snd.fst.get a)) (.int (-1)) (.int 1)))

theorem factor_cost (h : Fixed F z) (a : Fixed F i) :
    Fixed F (fun k => factorAt (z k) (i k)) := by
  have t := lookup_cost h.fst h.snd a
  exact (wide_at_cost h a).branch (.by_test (a.eq t.fst.fst) (.lit 0)
    ((read_cost h.fst t a).div (read_cost h.fst t t.fst.fst))) (.lit 0)

end NR53.Front
