import GMP.Time.Search.DeskLamp

/-!
# Processing the scan and reservation partitions of one new row
-/

namespace GMP.Search.Desk

open GMP.Cost GMP.Queries.Digit Mini Mini.Local Orbit

def row (b : System) (x : ℕ) : System := {b with high := Mini.only x}

def directed (z : Query × ℕ) :=
  let t := z.1.1.1
  Cost.bind (unit (t,z.2,z.2)) fun u =>
  active (t,z.1.2.1,z.1.1.2.2,u,z.1.2.2.2.1.2)

def fresh (z : Query × ℕ) : Run (Result Events) :=
  let v := z.1.1.2.2
  let f := z.1.2.2.2
  Cost.bind (directed z) fun r =>
  Cost.bind (Cost.frame Turn.run ((v,f),
    (z.1.1.1,z.1.1.2.1,r,v.2.1,z.1.2.2.1),f.2.1)) fun w =>
  let e := w.2.1.1
  let a := w.1.2
  ret ((e.1,e.2.1,w.1.1),(a.1,w.2.1.2,a.2.2),w.2.2)

theorem directed_expr : Expr Bit directed := by certify_cost [unit_expr,active_expr]
theorem fresh_checked : Checked Bit fresh := by certify_cost [directed_expr,Turn.run_checked]

variable {b : System} {p : Panel} {s : Phase} {C : Mini.Rel} {f : Face} {i : ℕ}

def sight (p : Panel) (u : Bool) (d : ℕ) (f : Face) (i : ℕ) : Control :=
  (p.1,p.2.1,(directed ((p,u,d,f),i)).1,p.2.2.2.1,d)

def merged (f : Face) (m : Turn.Parts) : Face := (f.1,m,f.2.2)
def stages (s : Phase) (C : Mini.Rel) : Turn.State := ⟨s.equiv,C⟩
def across (s : Phase) (u : Turn.State) : Phase := ⟨u.work,s.issued,s.due⟩

theorem Ready.sight (g : Ready b p) (h : Stored b s C f) (a : i < b.k) :
    (row b i).Displays (Desk.sight p b.up b.day f i) :=
  ⟨g.table,g.levels,g.table.active (A:=Mini.only i) (B:=b.low)
    (p:=((unit (p.1,i,i)).1,f.1.2)) g.entries ⟨g.table.only a,h.active.low⟩ b.up,g.entries.keys,rfl⟩

theorem directed_cost (z : Query × ℕ) : (directed z).2 ≤ 42 := by
  simp only [directed,Cost.bind,unit_cost]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (active_cost _) _) _) le_rfl

theorem fresh_eq {u : Bool} {d j : ℕ} {m : Turn.Parts} {a : Events}
    (h : Turn.run (sight p u d f i,f.2.1) = (((sight p u d f i,m),a),j)) :
    fresh ((p,u,d,f),i) =
      ((p,merged f m,a),(directed ((p,u,d,f),i)).2+(j+0+1)+1) := by
  unfold sight at h
  simp only [fresh,Cost.bind,Cost.frame,h,ret,merged]

theorem Stored.stages (h : Stored b s C f) : Turn.Valid b.k f.2.1 (Desk.stages s C) :=
  ⟨h.shown.good,h.valid,h.shown.partition,h.copy⟩

theorem Stored.merged (h : Stored b s C f) (a : b.high i) {u : Turn.State}
    {m : Turn.Parts} {l : List Signal} (v : Turn.Valid b.k m u)
    (k : Turn.History (row b i) (Desk.stages s C) l u) :
    Stored b (across s u) u.scan (Desk.merged f m) := by
  have sub : Included (row b i).edges b.edges := by
    intro x y q
    have eq : x = i := q.1
    exact ⟨eq.symm ▸ a,q.2⟩
  exact ⟨h.active,⟨v.work,v.forward,h.shown.issued,h.shown.due⟩,
    v.current,v.scan,h.funds.turn k sub⟩

theorem fresh_spec (g : Ready b p) (h : Stored b s C f) (hi : i < b.k)
    (a : b.high i) (rate : ℕ) :
    ∃ r l u j, fresh ((p,b.up,b.day,f),i) = ((p,r,l),j) ∧
      Stored b (across s u) u.scan r ∧ Turn.History (row b i) (stages s C) l.toList u ∧
      j + rate*l.size + (226+rate)*credit b.k u.work u.scan s.issued ≤
        249 + (226+rate)*credit b.k s.equiv C s.issued := by
  obtain ⟨m,l,t,j,r,u,v,c⟩ := turn_price (g.sight h hi) h.stages s.issued rate
  refine ⟨_,l,t,_,fresh_eq r,h.merged a u v,v,?_⟩
  have := directed_cost ((p,b.up,b.day,f),i)
  simp only [row,stages] at c
  omega

end GMP.Search.Desk

