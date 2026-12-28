import GMP.Time.Search.MiniTurn

/-!
# One emission at a new high turn
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

namespace Local.Turn

abbrev Outcome (b : System) :=
  Drain.One (Valid b.k) (Act b) (done b) (left b.k)

variable {b : System} {e : Control} {s : State} {m : Parts} {x y : ℕ}

theorem front_spec (g : b.Displays e) (h : Valid b.k m s) :
    Picks b.k (first b s) (front (e,m)).1 :=
  g.valid.pick (g.valid.firstMask (g.valid.exclude g.edges h.current) g.keys g.keys)

theorem merge_spec (g : b.Displays e) (h : Valid b.k m s)
    (a : x < b.k) (d : y < b.k) (f : first b s x y) (p : b.date x y = b.day) :
    Outcome b s (merge ((e,m),x,y)).1 := by
  simp only [merge,Cost.bind,ret,g.day]
  have f₁ := g.valid.weld h.forward a d
  have f₂ := g.valid.weld h.current a d
  generalize (weld (e.1,m.1,x,y)).1 = w at f₁ ⊢
  generalize (weld (e.1,m.2,x,y)).1 = u at f₂ ⊢
  exact .next (v:=join s x y) ⟨joinR.equiv h.work x y,joinR.equiv h.scan x y,
    f₁,f₂⟩
    (.merge a d f p) (remaining_weld h.scan a d f.1.1.2)

theorem check_spec (g : b.Displays e) (h : Valid b.k m s)
    (a : x < b.k) (d : y < b.k) (f : first b s x y) :
    Outcome b s (check ((e,m),x,y)).1 := by
  simp only [check,Cost.bind,branch,Cost.eq,date_spec g f.1.1.1,g.day,decide_eq_true_eq]
  by_cases p : b.date x y = b.day
  · rw [ite_eq_left p]
    exact merge_spec g h a d f p
  rw [ite_eq_right p]
  exact .halt h (.inr ⟨x,a,y,d,f,p⟩)

theorem pulse_spec (g : b.Displays e) (h : Valid b.k m s) :
    Outcome b s (pulse (e,m)).1 := by
  have v := front_spec g h
  cases f : (front (e,m)).1.1
  · have ord := b.order (R:=waiting b s) (fun _ _ w => w.1)
    have none := v.emptyFirst f ord.1 ord.2
    simp only [pulse,Cost.bind,branch,ret,f,Bool.false_eq_true,ite_false]
    exact .halt h (.inl none)
  obtain ⟨a,d,p⟩ := v.1 f
  simp only [pulse,Cost.bind,branch,ret,f,ite_true]
  exact check_spec g h a d p

end Local.Turn

end GMP.Search.Mini

