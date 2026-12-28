import GMP.Time.Search.Rated
import GMP.Time.Search.Current

/-!
# Interpretation and accounting after restoring the suffix

The saved key is interpreted using the very same header and search
state with which the calendar was opened. Processing a key leaves
a well-formed phase state even when it ends the search.
-/

namespace GMP.Search.Schedule

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change

variable {K Z X : Type} [LinearOrder K] {P : Dock K Z X} {D : Channel K}
  {n m k budget : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {A : Layout K n m} {I : Station Z → Prop} {R : Station Z → ℕ}
  {q : Station Z} {key : K} {f : Chart n m} {v : Run Core.Return}
  {u : Core.Outcome n m}

namespace Policy

variable (h : Policy P G s k A I R budget)
include h

theorem process (a : I q) (inv : A.inv (q.view G s))
    (pos : (P.opened q).1.1.2[(P.opened q).1.2]? = some key)
    (first : A.First (q.view G s) key)
    (pre : q.core.Ready G s (q.view G s) f)
    (act : A.act key (q.view G s) = u)
    (eff : Core.Effect G s (q.view G s) k f q.core u v) :
    rated G s I R (P.closed q).1 u (P.applyStep n m (P.closed q).1 v) := by
  obtain ⟨_,_,clock,ok,_⟩ := h.front a inv
  have eq : (P.closed q).1.core = q.core := congrArg Prod.snd clock
  have date : (P.closed q).1.round = k := (h.valid ok).1
  cases eff with
  | apply rows patch state ext move roll bill =>
    obtain ⟨same,good,price⟩ := h.commit a inv pos first act pre (.apply rows patch state ext move roll bill)
    exact P.apply_good date state (by rw [eq]; exact bill) same good price
  | @stop x y fee bill =>
    have one := P.apply_stop x y k G s R ok bill
    have view : (P.closed q).1.view G s = q.view G s := by simp only [Station.view,eq]
    rw [view,eq] at one
    exact one

variable (d : Matches D G s k A)
include d

theorem run_key (a : I q) (inv : A.inv (q.view G s))
    (pos : (P.opened q).1.1.2[(P.opened q).1.2]? = some key)
    (first : A.First (q.view G s) key) :
    rated G s I R (P.closed q).1 (A.act key (q.view G s))
      (((P.device D).lift (Names.decode n m)).update ((P.closed q).1,key)) := by
  obtain ⟨date,f,pre⟩ := h.valid a
  have eq := (h.front a inv).2.2.1
  have step := d.update pre key inv first
  have clock : (P.closed q).1.1 = (k,q.core) := eq.trans (Prod.ext date rfl)
  change rated G s I R (P.closed q).1 (A.act key (q.view G s))
    (P.applyStep n m (P.closed q).1 (D.update ((P.closed q).1.1,key)))
  rw [clock]
  exact h.process a inv pos first pre rfl step

end Policy
end GMP.Search.Schedule
