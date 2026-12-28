import GMP.Near.Cascade.Directory.Progress

/-!
# Committing an appended slice

The new span cannot be a child reference of an already processed
slot, including itself. Consequently all previously proved catalog
relationships survive the header update.
-/

namespace GMP.Near.Cascade.Directory

def location (z : Context) (w : State) (r : ℕ) : Merge.Span :=
  (w.1.size,Merge.count (plan z w.2 r))

def commit (z : Context) (w : State) (r : ℕ) (t : Merge.Page) : State :=
  (t,w.2.setIfInBounds r (location z w r))

variable {z : Context} {R K n r s i j : ℕ} {w : State} {a : Spans} {v : Merge.Span}
    {t : Merge.Page} {d : Bool}

theorem same (a : Spans) (v : Merge.Span) (hr : r < a.size) :
    span (a.setIfInBounds r v) r = v := by simp [span,hr]

theorem other (a : Spans) (v : Merge.Span) (ne : r ≠ s) :
    span (a.setIfInBounds r v) s = span a s := by simp [span,ne]

theorem volume_write (hr : r < n) (lt : r < a.size) (old : span a r = (0,0)) (v : Merge.Span) :
    volume n (a.setIfInBounds r v) = volume n a + v.2 := by
  have cells (s : ℕ) :
      (span (a.setIfInBounds r v) s).2 = (span a s).2 + if r = s then v.2 else 0 := by
    by_cases eq : r = s
    · subst s
      rw [same a v lt,old,ite_eq_left rfl,Nat.zero_add]
    rw [other a v eq,ite_eq_right eq,Nat.add_zero]
  simp only [volume,cells,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_range,ite_eq_left hr]

theorem At.independent (p : At z i r) (h : Ready z R K) (done : Before z (i+1) s) (d : Bool) :
    r ≠ child z s d := by
  intro eq
  have yes : live z (child z s d) := eq ▸ p.1
  have lt := h.earlier yes
  rw [← eq,p.2] at lt
  exact lt.not_ge (Nat.le_of_lt_succ done.2)

theorem At.preserve (p : At z i r) (h : Ready z R K) (done : Before z (i+1) s)
    (a : Spans) (v : Merge.Span) :
    plan z (a.setIfInBounds r v) s = plan z a s := by
  rw [plan,plan,Directory.other a v (p.independent h done false),Directory.other a v (p.independent h done true)]

theorem Progress.commit (b : Progress z K i w) (h : Ready z R K) (p : At z i r)
    (built : Merge.Done (plan z w.2 r) w.1 t) :
    Progress z K (i+1) (Directory.commit z w r t) := by
  have lt := p.1.bound.trans_eq b.size.symm
  have empty := b.idle r (fun old => old.2.ne p.2)
  simp only [Directory.commit]
  refine ⟨Array.size_setIfInBounds.trans b.size,?_,?_,?_⟩
  · rw [built.size,volume_write p.1.bound lt empty,← b.volume]
    rfl
  · intro s done
    simp only [Complete,p.preserve h done]
    by_cases eq : r = s
    · subst s
      rw [same _ _ lt]
      exact ⟨built.filled,b.bound h p⟩
    rw [other _ _ eq]
    have prev := b.complete _ ((p.other h (Ne.symm eq)).mp done)
    exact ⟨prev.1.later built.ext,prev.2⟩
  intro s no
  have eq : r ≠ s := by
    intro eq
    subst s
    exact no ((next_iff z i r).mpr (.inr p))
  rw [other _ _ eq]
  exact b.idle _ (fun prev => no (prev.monotone (Nat.le_succ _)))

end GMP.Near.Cascade.Directory
