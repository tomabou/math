import GMP.Time.Search.DeskView

/-!
# Exposing an orientation to the checked reservation loop
-/

namespace GMP.Search.Desk

open GMP.Cost GMP.Queries.Digit Mini Mini.Local Orbit

abbrev Result (X : Type) := Panel × Face × X

def incidence (z : Query) :=
  active (z.1.1,z.2.1,z.1.2.2,z.2.2.2.1)

def calendar (z : Query) : Run (Result Events) :=
  let v := z.1.2.2
  let f := z.2.2.2
  Cost.bind (incidence z) fun r =>
  Cost.bind (Cost.frame settle ((v,f),
    (z.1.1,z.1.2.1,r,v.2.1,z.2.2.1),f.2.1.1,f.2.2)) fun w =>
  let e := w.2.1.1
  let m := w.2.1.2
  let a := w.1.2
  ret ((e.1,e.2.1,w.1.1),(a.1,(m.1,a.2.1.2),m.2.1,0),w.2.2)

theorem incidence_expr : Expr Bit incidence := by certify_cost [active_expr]
theorem calendar_checked : Checked Bit calendar := by certify_cost [incidence_expr,settle_checked]

variable {b : System} {p : Panel} {s : Phase} {C : Mini.Rel} {f : Face}

def display (p : Panel) (u : Bool) (d : ℕ) (f : Face) : Control :=
  (p.1,p.2.1,(incidence (p,u,d,f)).1,p.2.2.2.1,d)

def ending (f : Face) (m : Ledger) : Face := (f.1,(m.1,f.2.1.2),m.2.1,0)

theorem Ready.display (g : Ready b p) (h : Stored b s C f) :
    b.Displays (Desk.display p b.up b.day f) :=
  ⟨g.table,g.levels,g.table.active g.entries h.active b.up,g.entries.keys,rfl⟩

theorem incidence_cost (z : Query) : (incidence z).2 ≤ 35 := active_cost _

theorem calendar_eq {u : Bool} {d j : ℕ} {m : Ledger} {a : Events}
    (h : settle (display p u d f,ledger f) = (((display p u d f,m),a),j)) :
    calendar (p,u,d,f) =
      ((p,ending f m,a),(incidence (p,u,d,f)).2+(j+0+1)+1) := by
  unfold display ledger at h
  simp only [calendar,Cost.bind,Cost.frame,h,ret,ending]

theorem Stored.ending (h : Stored b s C f) {m : Ledger} {t : Phase}
    (u : t.Shows b.k m) (v : Paid b t.equiv t.issued) :
    Stored b (clear t) C (Desk.ending f m) :=
  ⟨h.active,⟨u.good,u.partition,u.issued,Represents.zero _⟩,h.copy,h.valid,v⟩

theorem calendar_spec (g : Ready b p) (h : Stored b s C f) (rate : ℕ) :
    ∃ r a t j, calendar (p,b.up,b.day,f) = ((p,r,a),j) ∧
      Stored b (clear t) C r ∧ Phase.History b s a.toList t ∧
      j + rate*a.size + (226+rate)*credit b.k t.equiv C t.issued ≤
        272 + (226+rate)*credit b.k s.equiv C s.issued := by
  obtain ⟨m,a,t,j,r,u,v,w,c⟩ := settle_price (g.display h) h.shown h.funds C rate
  refine ⟨_,a,t,_,calendar_eq r,h.ending u w,v,?_⟩
  have := incidence_cost (p,b.up,b.day,f)
  omega

end GMP.Search.Desk

