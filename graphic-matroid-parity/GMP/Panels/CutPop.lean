import GMP.Panels.CutAccount

/-!
# One suffix of old ancestors is popped

The first retained ancestor also certifies containment in all
remaining ancestors. None of them is visited again in this update.
-/

namespace GMP.Panels.Cuts

open GMP.Cost Colors Dispatch

variable {S : Type} {n j len : ℕ} {F : Forest} (q : Directory S)

def popping (len j : ℕ) (F : Forest) (p : Facts) (h : Clock) (s : Slots) (a : Domain S) :=
  untilFrom (fun i t => pop q (i,t)) len j (stage F p h s a)

variable {q} {C : Catalog q n} {p : Facts} {s : Slots} {a : Domain S} {u : Mark n}
  {f : Map n} {h : Clock} {past future : List ℕ}

theorem Calendar.pop (cal : Calendar s p.1 p.2.1 h past future)
    (ok : Ready C F f u a) (prop : Proper F past) (chain : Chain F past)
    (limit : past.length < len) (j : ℕ) :
    Recorded C F f p s a u past (eligible F p.2.2.1 past) future
      (popping q len j F p h s a) (bank C u a + left past future + 16) := by
  induction past generalizing a u h len j with
  | nil =>
    have zero : h.1 = p.1 := by simpa using cal.first
    cases len with
    | zero => omega
    | succ len =>
      simp only [popping,untilFrom,pop_finished q F p h s a j zero,ite_true]
      exact (Recorded.idle ok cal (.nil _ _ _) 4).pad (by omega)
  | cons i xs ih =>
    obtain ⟨lo,atTop,tail⟩ := cal.top
    have proper := prop i List.mem_cons_self
    cases len with
    | zero => omega
    | succ len =>
      by_cases on : Covers F i p.2.2.1
      · obtain ⟨e,g⟩ := chain.stays on
        rw [e]
        simp only [popping,untilFrom,pop_stop q lo atTop proper on a j,ite_true]
        exact Recorded.idle ok cal (g a.1) 16
      · obtain ⟨hidden,v,changed,cost⟩ := ok.purge proper
        have next := ih tail changed.ready
          (fun x m => prop _ (List.mem_cons_of_mem _ m))
          (List.pairwise_cons.mp chain).2
          (len := len) (by rw [List.length_cons] at limit; omega) (j+1)
        rw [eligible_no on]
        simp only [popping,untilFrom,pop_drop q lo atTop proper on a j,
          Bool.false_eq_true,ite_false]
        apply next.prepend changed ok.linked.size hidden on
        rw [left,left,List.length_cons,Nat.mul_succ]
        omega

end GMP.Panels.Cuts
