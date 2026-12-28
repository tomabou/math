import GMP.Panels.CutPost

/-!
# Exact effect of one change of terminal

Only the old active stack and the newly eligible part of the
descendant schedule enter the output restriction.
-/

namespace GMP.Panels.Cuts

open GMP.Cost Colors Dispatch

variable {S : Type} {n : ℕ} {F : Forest} {q : Directory S} {C : Catalog q n}
  {p : Facts} {s : Slots} {a : Domain S} {u : Mark n} {f : Map n}
  {h : Clock} {past future now : List ℕ}

theorem Calendar.limit (cal : Calendar s p.1 p.2.1 h past (now++future)) :
    past.length < s.size+1 ∧ now.length < s.size+1 := by
  obtain ⟨e,le,t,m,_,_⟩ := cal
  rw [List.length_append] at t
  omega

theorem events_eq (q : Directory S) (F : Forest) (p : Facts) (h : Clock) (s : Slots)
    (a : Domain S) (k : Clock) (t : Slots) (b : Domain S)
    (same : (popping q (s.size+1) 0 F p h s a).1 = stage F p k t b) :
    let z := posting q (s.size+1) 0 F p k t b
    events q (stage F p h s a) =
      (z.1,(popping q (s.size+1) 0 F p h s a).2+z.2+5) := by
  unfold popping at same
  have len : (stage F p h s a).1.2.2.size = s.size := rfl
  simp only [events,Cost.bind,Cost.size,Cost.add,frame,finiteUntil,repeatUntil,popping,posting,
    len,same,Prod.mk.injEq,true_and]
  omega

theorem Calendar.events (cal : Calendar s p.1 p.2.1 h past (now++future))
    (ok : Ready C F f u a) (old : Proper F past) (prop : Proper F (now++future))
    (chain : Chain F past)
    (active : ∀ i ∈ now, (F.node i).base < p.2.2.2)
    (later : ∀ i ∈ future, ¬ (F.node i).base < p.2.2.2) :
    Recorded C F f p s a u (past++now)
      ((eligible F p.2.2.1 now).reverse ++ eligible F p.2.2.1 past) future
      (Cuts.events q (stage F p h s a)) (bank C u a + left past (now++future) + 31) := by
  have x := cal.pop ok old chain cal.limit.1 0
  obtain ⟨v,ef,pay⟩ := x.charge
  let t := popping q (s.size+1) 0 F p h s a
  have same : t.1 = stage F p t.1.1.1.2 t.1.1.2.2 t.1.2 :=
    Prod.ext (Prod.ext (Prod.ext x.facts.1 rfl) (Prod.ext x.facts.2 rfl)) rfl
  have y := x.window.post ef.ready prop active later cal.limit.2 0
  obtain ⟨w,final,pay'⟩ := y.charge
  rw [events_eq q F p h s a _ _ _ same]
  refine ⟨y.facts,x.external.trans y.external,y.window,x.hidden.append y.hidden,
    w,ef.trans final,?_⟩
  dsimp only
  unfold t
  omega

end GMP.Panels.Cuts
