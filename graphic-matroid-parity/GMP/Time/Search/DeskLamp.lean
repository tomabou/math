import GMP.Time.Search.DeskMarks

/-!
# Activating a scan slot without scanning its neighbors
-/

namespace GMP.Search.Desk

open GMP.Cost GMP.Queries.Digit Mini Mini.Local Orbit

def alter (b : System) (h : Bool) (i : ℕ) : System :=
  if h then {b with high := openR b.high i} else {b with low := openR b.low i}

def wake (z : Kit × Face × Bool × ℕ) : Run Face :=
  let f := z.2.1
  branch (ret z.2.2.1)
    (fun _ =>
      Cost.bind (light (z.1,f.1.1,z.2.2.2)) fun r => ret ((r,f.1.2),f.2))
    (fun _ =>
      Cost.bind (light (z.1,f.1.2,z.2.2.2)) fun r => ret ((f.1.1,r),f.2))

theorem wake_expr : Expr Bit wake := by certify_cost [light_expr]
theorem wake_cost (z : Kit × Face × Bool × ℕ) : (wake z).2 = 15 := by
  rcases z with ⟨t,f,h,i⟩
  cases h <;> rfl

variable {b c : System} {p : Panel} {s : Phase} {C : Mini.Rel} {f : Face} {i : ℕ}

theorem Stored.advance (h : Stored b s C f) (v : Advance b c) (g : Good c)
    {l : Lamps} (q : Lights c.k c.high c.low l) : Stored c s C (l,f.2) := by
  have u := h.shown
  have w := h.copy
  rw [v.size] at u w
  exact ⟨q,u,w,h.valid,h.funds.advance v g⟩

theorem wake_spec (g : Ready b p) (h : Stored b s C f) (a : i < b.k) {u : Bool}
    (v : Advance b (alter b u i)) (w : Good (alter b u i)) :
    Stored (alter b u i) s C (wake (p.1,f,u,i)).1 := by
  cases u
  · exact h.advance v w (l:=(f.1.1,(light (p.1,f.1.2,i)).1))
      ⟨h.active.high,g.table.light h.active.low a⟩
  exact h.advance v w (l:=((light (p.1,f.1.1,i)).1,f.1.2))
      ⟨g.table.light h.active.high a,h.active.low⟩

theorem high_advances (b : System) (x : ℕ) (off : ¬liveSlot b x) :
    Advance b (alter b true x) := by
  refine ⟨rfl,fun _ h => .inl h,fun _ h => h,fun _ _ => rfl,?_,fun _ _ _ h n => (n h).elim⟩
  intro i j u _
  constructor
  · exact fun q => ⟨.inl q.1,q.2⟩
  exact fun q => ⟨q.1.resolve_right (fun e => off (e ▸ u)),q.2⟩

theorem low_advances (b : System) (x : ℕ) (off : ¬liveSlot b x)
    (late : ∀ i, b.low i → b.index i < b.index x) :
    Advance b (alter b false x) := by
  refine ⟨rfl,fun _ h => h,fun _ h => .inl h,fun _ _ => rfl,?_,?_⟩
  · intro i j _ u
    constructor
    · exact fun q => ⟨q.1,.inl q.2.1,q.2.2⟩
    exact fun q => ⟨q.1,q.2.1.resolve_right (fun e => off (e ▸ u)),q.2.2⟩
  intro i j h z n
  have eq : j = x := Or.resolve_left z n
  subst j
  exact late _ h

end GMP.Search.Desk

