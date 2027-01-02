import NR15.Islet.Actions

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Islet

open NR53 NR53.Front NR15.Scan
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {i j k l n m h b p q u v : ℕ} {a d : Desk F} {x : Front.Data F}
  {z : Front.Job F} {f : Mem Bool} {σ : Mem ℕ}


namespace Working
variable (w : Working z f)
include w

theorem ptr (p : live z.1.1 f i) : live z.1.1 f (slot (pointers z (info z)) i) := by
  have t := w.ready.pointer _ p
  have u (j : ℕ) (q : live z.1.1 f j) : live z.1.1 f (if j+1 = 0 then i else j+1-1) := by
    simpa using q
  rw [slot,pointers]
  split
  · rw [paint_apply,moveLink]
    split
    · split
      · exact u _ w.here
      exact t
    exact t
  split
  next h =>
    by_cases b : i = z.1.1.2.1 (point z)
    · rw [b,store_same]
      simpa using w.hits h
    rw [store_other _ _ b]
    exact t
  exact t

theorem step : Valid z.1.1 f (Front.write z (info z)) := by
  refine ⟨fun _ p => w.ptr p,?_,fun _ t u => w.empty t u,?_,?_⟩
  · intro j h
    simp only [Front.write,paint_apply]
    split
    · exact w.new_key h
    exact w.ready.head _ h
  · intro j h u
    simp only [Front.write,paint_apply,w.off h u,w.ready.cold _ h u,ite_self]
  intro j h u
  have s : j ≠ z.1.1.2.1 (point z) := fun e => by
    rw [e,(w.openAt.pivot w.here).2] at u
    contradiction
  simp only [Front.write,pointers]
  split
  · simp [paint_apply,moveLink,w.misses h u,w.ready.link _ h u]
  split
  · rw [store_other _ _ s,w.ready.link _ h u]
  exact w.ready.link _ h u

end Working

theorem Closed.valid (g : Closed x f) (k : ℕ) (q : k ≤ count x) :
    Valid x f (course x k) := by
  induction k with
  | zero => exact g.start
  | succ k ih =>
    have t := ih (by omega)
    have p : 0 < x.1.1 := Nat.pos_of_ne_zero fun e => by simp [count,e] at q
    rw [course,scan,visit]
    split
    next u =>
      exact Working.step ⟨g,t,t.active g (Nat.mod_lt _ p) u⟩
    exact t

theorem Closed.cold (g : Closed x f) (t : i < x.1.1) (v : f i = false) :
    Front.lookup x (scanAll x) i = zeroCard (x.2.1 i) :=
  (g.valid _ le_rfl).sleeping g t v


end NR15.Islet
