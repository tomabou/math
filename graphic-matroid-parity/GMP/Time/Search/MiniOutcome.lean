import GMP.Time.Search.MiniActions

/-!
# Cost and semantics of one calendar decision
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

namespace Local

abbrev Outcome (b : System) :=
  Drain.One (Phase.Shows b.k) (Phase.Act b) (Phase.done b) (Phase.left b.k)

variable {b : System} {e : Control} {s : Phase} {m : Ledger} {x y : ℕ}

theorem merge_spec (g : b.Displays e) (h : s.Shows b.k m) (c : s.closed b)
    (a : x < b.k) (d : y < b.k) (f : s.first b x y) :
    Outcome b s (merge ((e,m),x,y)).1 := by
  simp only [merge,Cost.bind,ret,g.day]
  have q := g.valid.weld h.partition a d
  generalize (weld (e.1,m.1,x,y)).1 = w at q ⊢
  exact .next (v:=s.join x y) ⟨joinR.equiv h.good x y,q,h.issued,h.due⟩
    (.merge c a d f) (Nat.add_lt_add_left (remaining_weld h.good a d f.1.1.1.2) _)

theorem issue_next (g : b.Displays e) (h : s.Shows b.k m)
    (a : x < b.k) (d : y < b.k) (f : s.fresh b x y)
    {p : ℕ} (v : Represents b.k p (s.reserve b x y).due) :
    Outcome b s (((m.1,(stamp (e.1,m.2.1,x,y)).1,p),false,b.date x y,x,y),false) :=
  .next (v:=s.reserve b x y) ⟨h.good,h.partition,g.valid.stamp h.issued a d,v⟩
    (.issue a d f) (Nat.add_lt_add_right (remaining_stamp a d f.2) _)

theorem issue_spec (g : b.Displays e) (h : s.Shows b.k m)
    (a : x < b.k) (d : y < b.k) (f : s.fresh b x y) :
    Outcome b s (issue ((e,m),x,y)).1 := by
  simp only [issue,Cost.bind,ret,branch,Cost.eq,date_spec g f.1.1.1.1,g.day,
    decide_eq_true_eq]
  by_cases p : b.date x y = b.day
  · rw [ite_eq_left p]
    apply issue_next g h a d f
    simpa only [Phase.reserve,ite_eq_left p] using g.valid.stamp h.due a d
  rw [ite_eq_right p]
  apply issue_next g h a d f
  simpa only [Phase.reserve,ite_eq_right p] using h.due

theorem advance_spec (g : b.Displays e) (h : s.Shows b.k m) (c : s.closed b) :
    Outcome b s (advance (e,m)).1 := by
  have v := front_spec g h
  cases f : (front (e,m)).1.1
  · have ord := b.order (R:=s.today b) (fun _ _ w => w.1.1)
    have none := v.emptyFirst f ord.1 ord.2
    simp only [advance,Cost.bind,branch,ret,f,Bool.false_eq_true,ite_false]
    exact .halt h ⟨c,none⟩
  obtain ⟨a,d,p⟩ := v.1 f
  simp only [advance,Cost.bind,branch,ret,f,ite_true]
  exact merge_spec g h c a d p

theorem pulse_spec (g : b.Displays e) (h : s.Shows b.k m) :
    Outcome b s (pulse (e,m)).1 := by
  have v := wanted_spec g h
  cases f : (wanted (e,m)).1.1
  · have c : s.closed b := fun ⟨x,a,y,d,p⟩ => v.2 f _ a _ d p
    simp only [pulse,Cost.bind,branch,ret,f,Bool.false_eq_true,ite_false]
    exact advance_spec g h c
  obtain ⟨a,d,p⟩ := v.1 f
  simp only [pulse,Cost.bind,branch,ret,f,ite_true]
  exact issue_spec g h a d p

end Local

end GMP.Search.Mini

