import GMP.Panels.CutPop

/-!
# Processing events newly below the terminal height
-/

namespace GMP.Panels.Cuts

open GMP.Cost Colors Dispatch

variable {S : Type} {n j len : ℕ} {F : Forest} (q : Directory S)

def posting (len j : ℕ) (F : Forest) (p : Facts) (h : Clock) (s : Slots) (a : Domain S) :=
  untilFrom (fun i t => post q (i,t)) len j (stage F p h s a)

variable {q} {C : Catalog q n} {p : Facts} {s : Slots} {a : Domain S} {u : Mark n}
  {f : Map n} {h : Clock} {past future now : List ℕ}

theorem Calendar.waiting (cal : Calendar s p.1 p.2.1 h past future)
    (ok : Ready C F f u a) (prop : Proper F future)
    (later : ∀ i ∈ future, ¬ (F.node i).base < p.2.2.2) (len j : ℕ) :
    Recorded C F f p s a u [] past future (posting q (len+1) j F p h s a)
      (bank C u a + left past future + 10) := by
  cases future with
  | nil =>
    have e : h.2 = p.2.1 := by simpa using cal.last.symm
    simp only [posting,untilFrom,post_finished q F p h s a j e,ite_true]
    exact (Recorded.idle ok cal (.nil _ _ _) 4).pad (by omega)
  | cons i ys =>
    obtain ⟨lt,look,_⟩ := cal.peek
    have stop := post_stop q lt look (prop _ List.mem_cons_self) (later _ List.mem_cons_self) a j
    simp only [posting,untilFrom,stop,ite_true]
    exact Recorded.idle ok cal (.nil _ _ _) 10

theorem Calendar.post (cal : Calendar s p.1 p.2.1 h past (now++future))
    (ok : Ready C F f u a) (prop : Proper F (now++future))
    (active : ∀ i ∈ now, (F.node i).base < p.2.2.2)
    (later : ∀ i ∈ future, ¬ (F.node i).base < p.2.2.2)
    (limit : now.length < len) (j : ℕ) :
    Recorded C F f p s a u now ((eligible F p.2.2.1 now).reverse ++ past) future
      (posting q len j F p h s a) (bank C u a + left past (now++future) + 10) := by
  induction now generalizing a u h s past len j with
  | nil =>
    cases len with
    | zero => omega
    | succ len => exact cal.waiting ok prop later len j
  | cons i xs ih =>
    rw [List.cons_append] at cal prop
    obtain ⟨lt,look,tail⟩ := cal.peek
    have hi := prop _ List.mem_cons_self
    have now := active _ List.mem_cons_self
    have rest : Proper F (xs++future) := fun _ m => prop _ (List.mem_cons_of_mem _ m)
    have more := fun x (m : x ∈ xs) => active x (List.mem_cons_of_mem _ m)
    cases len with
    | zero => omega
    | succ len =>
      have cap : xs.length < len := by rw [List.length_cons] at limit; omega
      by_cases on : Covers F i p.2.2.1
      · obtain ⟨stable,pushed⟩ := cal.push
        have next := ih pushed ok rest more cap (j+1)
        rw [eligible_yes on,List.reverse_cons,List.append_assoc,List.singleton_append]
        simp only [posting,untilFrom,post_push q lt look hi now on a j,
          Bool.false_eq_true,ite_false]
        apply next.covering stable on
        simp only [left,List.length_append,List.length_cons]
        omega
      · obtain ⟨hidden,v,changed,cost⟩ := ok.purge hi
        have next := ih tail changed.ready rest more cap (j+1)
        rw [eligible_no on]
        simp only [posting,untilFrom,post_drop q lt look hi now on a j,
          Bool.false_eq_true,ite_false]
        apply next.prepend changed ok.linked.size hidden on
        simp only [left,List.length_append,List.length_cons]
        omega

end GMP.Panels.Cuts
