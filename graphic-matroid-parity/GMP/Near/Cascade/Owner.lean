import GMP.Near.Cascade.Atlas

/-!
# Catalog ranges and physical size
-/

namespace GMP.Near.Cascade

open GMP.Cluster GMP.Cost GMP.Near.Radix GMP.Near.Sample GMP.Near.Virtual GMP.Near.Route
open GMP.Near.Fixed GMP.Reduction.ArrayCode

variable {x : Frame} {R K r u v i j e f : ℕ} {d : Atlas}

theorem location (e : ℕ) : e = enter (e/2) ∨ e = leave (e/2) := by
  unfold enter leave
  omega

theorem location_enter (u : ℕ) : enter u/2 = u := by unfold enter; omega

theorem location_leave (u : ℕ) : leave u/2 = u := by unfold leave; omega

theorem Ordered.owner_stamp (h : Ordered x R K d) (he : e < events x.a #[])
    (hr : r < R) (left : start d r ≤ position d.1 e) (right : position d.1 e < stop d r) :
    (stamp x.s x.a #[] R x.H e).1 = r := by
  have live := h.link.reg.root_live hr
  rw [h.left hr] at left
  rw [h.right hr] at right
  have a := h.sweep.sorted.before (enter_lt live _) he left
  have b := h.sweep.sorted.before he (leave_lt live _) (Nat.le_of_lt_succ right)
  rw [stamp_enter x.s _ _ _ live] at a
  rw [stamp_leave x.s _ _ _ live] at b
  have eq : owner x.a (r+1) = r := congrArg Prod.fst (h.link.reg.root _ hr)
  simp only [Before,beginKey,endKey,eq] at a b
  omega

theorem Ordered.owner_bounds (h : Ordered x R K d) (hr : r < R) (live : Live x.a u)
    (eq : owner x.a u = r) :
    start d r ≤ position d.1 (enter u) ∧ position d.1 (leave u) < stop d r := by
  rw [h.left hr,h.right hr]
  by_cases root : r+1 = u
  · subst u
    exact ⟨le_rfl,Nat.lt_succ_self _⟩
  have all := h.link.root_above live
  rw [eq] at all
  have less := h.sweep.nested (h.link.reg.root_live hr) live ⟨all,root⟩
  exact ⟨less.1.le,Nat.lt_succ_of_lt less.2⟩

theorem Ordered.absolute (h : Ordered x R K d) (hr : r < R) (hi : i < length d r) :
    start d r+i < events x.a #[] := by
  unfold length at hi
  exact lt_of_lt_of_le (by omega) (h.range hr).2

theorem Ordered.at_event (h : Ordered x R K d) (hr : r < R) (hi : i < length d r) :
    position d.1 (event d r i) = start d r+i :=
  h.sweep.sorted.pos_get (h.absolute hr hi)

theorem Ordered.event_stamp (h : Ordered x R K d) (hr : r < R) (hi : i < length d r) :
    (stamp x.s x.a #[] R x.H (event d r i)).1 = r := by
  have lt : event d r i < events x.a #[] := h.sweep.sorted.valid _ (h.absolute hr hi)
  apply h.owner_stamp lt hr
  · exact (Nat.le_add_right _ _).trans_eq (h.at_event hr hi).symm
  rw [h.at_event hr hi]
  unfold length at hi
  omega

theorem Ordered.active (h : Ordered x R K d) (hr : r < R) (hi : i < length d r) :
    Live x.a (event d r i/2) ∧ owner x.a (event d r i/2) = r ∧
    (stamp x.s x.a #[] R x.H (event d r i)).2.1 = key x d r i := by
  have lt : event d r i < 2*x.a.size := h.sweep.sorted.valid _ (h.absolute hr hi)
  have eq := h.event_stamp hr hi
  simp only [stamp,ite_eq_left lt,key,coordinate,Frame.id] at eq ⊢
  split at eq
  next empty => exact (hr.ne eq.symm).elim
  next live =>
    refine ⟨live,?_,?_⟩
    · split at eq <;> exact eq
    rw [ite_eq_right live]
    split <;> rfl

theorem Ordered.sorted (h : Ordered x R K d) (hr : r < R)
    (le : i ≤ j) (hj : j < length d r) : key x d r i ≤ key x d r j := by
  have hi := le.trans_lt hj
  have cmp := h.sweep.sorted.order _ _ (Nat.add_le_add_left le (start d r)) (h.absolute hr hj)
  unfold Before at cmp
  change Before (stamp x.s x.a #[] R x.H (event d r i))
    (stamp x.s x.a #[] R x.H (event d r j)) at cmp
  simp only [Before,h.event_stamp hr hi,h.event_stamp hr hj,
    (h.active hr hi).2.2,(h.active hr hj).2.2] at cmp
  omega

end GMP.Near.Cascade
