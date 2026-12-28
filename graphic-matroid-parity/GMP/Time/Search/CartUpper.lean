import GMP.Time.Search.CartBridge

/-!
# Registering a mutation, trimming the old shelf and resuming the cursor
-/

namespace GMP.Search.Cart

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal Quire Bindery Purse Phase

variable {X : Type} {lib : GMP.Search.Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m i j r l b c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {u v w : Node n m} {R : Probe.Rows}
  {T : Body n m} {f' : Chart n m} {q' : Change.Core} {o : Change.Order} {D : Tolls.Shelf GrowKey}
  {U W : City.Signal}

variable {hot : Bool} {L : List (Node n m)} {xs : List (Node n m)}
  {live : Node n m → Bool} {lev : Node n m → ℕ} {B' : District.Book}

variable {J J' : Shelf JoinKey} {D' : Shelf GrowKey} {a d h p p' : ℕ}

def issue (lib : GMP.Search.Desk.Library X) (hot : Bool) (z : Frame X × Change.Order) :
    Run (Frame X) :=
  Cost.bind (Cost.frame (Bindery.add lib hot)
    (z.1.1.1,z.2.2,z.1.2.1,z.1.1.2,z.1.2.2)) fun v =>
  ret ((v.1,v.2.2.2.1),v.2.2.1,v.2.2.2.2)

def changeLow (lib : GMP.Search.Desk.Library X) (z : Lower X × Change.Order) :
    Run (Lower X) :=
  Cost.bind (Cost.frame (issue lib true) (z.1.2,z.1.1,z.2)) fun v =>
  Cost.bind (Cost.frame (trim Schedule.lower) ((v.1.1,v.2.2),v.2.1,v.1.2)) fun t =>
  low lib ((t.2.1,t.1.2),t.1.1,t.2.2)

def changeHigh (lib : GMP.Search.Desk.Library X) (z : Upper X × Change.Order) :
    Run (Upper X) :=
  Cost.bind (Cost.frame (issue lib false) (z.1.2,z.1.1,z.2)) fun v =>
  Cost.bind (Cost.frame (trim Schedule.upper) (v.2.2,v.2.1,v.1)) fun t =>
  high lib ((t.2.1,t.1),t.2.2)

section

variable {H Y K R P D : Type}

private theorem checking_issue
    {f : R × H × K × Y → Run (R × H × K × Y)} (g : Checked Bit f) :
    Checked Bit (fun z : ((ℕ × K) × H × Y) × P × R =>
      Cost.bind (Cost.frame f (z.1.1.1,z.2.2,z.1.2.1,z.1.1.2,z.1.2.2)) fun v =>
      ret ((v.1,v.2.2.2.1),v.2.2.1,v.2.2.2.2)) := by
  certify_cost

private theorem checking_low
    {f : (K × Y) × P → Run (K × Y)} {g : K × D → Run (K × D)}
    {h : (K × Y) × ℕ × D → Run ((K × Y) × ℕ × D)}
    (u : Checked Bit f) (v : Checked Bit g) (w : Checked Bit h) :
    Checked Bit (fun z : ((K × Y) × ℕ × D) × P =>
      Cost.bind (Cost.frame f (z.1.2,z.1.1,z.2)) fun v =>
      Cost.bind (Cost.frame g ((v.1.1,v.2.2),v.2.1,v.1.2)) fun t =>
      h ((t.2.1,t.1.2),t.1.1,t.2.2)) := by
  certify_cost

private theorem checking_high
    {f : (K × Y) × P → Run (K × Y)} {g : K × D → Run (K × D)}
    {h : (K × Y) × D → Run ((K × Y) × D)}
    (u : Checked Bit f) (v : Checked Bit g) (w : Checked Bit h) :
    Checked Bit (fun z : ((K × Y) × D) × P =>
      Cost.bind (Cost.frame f (z.1.2,z.1.1,z.2)) fun v =>
      Cost.bind (Cost.frame g (v.2.2,v.2.1,v.1)) fun t =>
      h ((t.2.1,t.1),t.2.2)) := by
  certify_cost

end

theorem issue_checked (lib : GMP.Search.Desk.Library X) (hot : Bool) :
    Checked Bit (issue lib hot) := by
  exact checking_issue (P:=Change.Plan) (add_checked lib hot)

theorem changeLow_checked (lib : GMP.Search.Desk.Library X) : Checked Bit (changeLow lib) := by
  exact checking_low (issue_checked lib true) (trim_checked Schedule.lower) (low_checked lib)

theorem changeHigh_checked (lib : GMP.Search.Desk.Library X) : Checked Bit (changeHigh lib) := by
  exact checking_high (issue_checked lib false) (trim_checked Schedule.upper) (high_checked lib)

end GMP.Search.Cart

/-!
# Decomposing the actual execution at a successful mutation
-/

namespace GMP.Search.Cart

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal Quire Bindery Purse Phase

variable {X : Type} {lib : GMP.Search.Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m i j r l b c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {u v w : Node n m} {R : Probe.Rows}
  {T : Body n m} {f' : Chart n m} {q' : Change.Core} {o : Change.Order} {D : Tolls.Shelf GrowKey}
  {U W : City.Signal}

variable {hot : Bool} {L : List (Node n m)} {xs : List (Node n m)}
  {live : Node n m → Bool} {lev : Node n m → ℕ} {B' : District.Book}

variable {J J' : Shelf JoinKey} {D' : Shelf GrowKey} {a d h p p' : ℕ}

attribute [local irreducible] Bindery.add trim low high

theorem issue_eq
    (g : Bindery.add lib hot (o.2,desk E B V q) = ((o.2,desk E B' V' q),c)) :
    issue lib hot (frame E k q B V,o) = (frame E k q B' V',c+1) := by
  simp only [desk] at g
  simp only [issue,frame,box,Cost.frame,Cost.bind,ret,g,add_zero]

attribute [local irreducible] issue

variable {V'' : Calendar.Clock X} {D'' : Shelf GrowKey} {J'' : Shelf JoinKey}

theorem changeLow_eq
    (g : Bindery.add lib true (o.2,desk E B V q) = ((o.2,desk E B' V' q),c))
    (y : trim Schedule.lower ((k,q),D) = (((k,q),D'),d))
    (e : low lib (frame E k q B' V',i,D') = ((frame E k q B' V'',j,D''),a)) :
    changeLow lib ((frame E k q B V,i,D),o) =
      ((frame E k q B' V'',j,D''),c+1+(d+a+1)+1) := by
  have b := issue_eq (k:=k) g
  simp only [frame] at b e
  simp only [changeLow,frame,Cost.bind,Cost.frame,b,y,e]

theorem changeHigh_eq
    (g : Bindery.add lib false (o.2,desk E B V q) = ((o.2,desk E B' V' q),c))
    (y : trim Schedule.upper ((k,q),J) = (((k,q),J'),d))
    (e : high lib (frame E k q B' V',J') = ((frame E k q B' V'',J''),a)) :
    changeHigh lib ((frame E k q B V,J),o) =
      ((frame E k q B' V'',J''),c+1+(d+a+1)+1) := by
  have b := issue_eq (k:=k) g
  simp only [frame] at b e
  simp only [changeHigh,frame,Cost.bind,Cost.frame,b,y,e]

end GMP.Search.Cart

/-!
# Resuming the lower selector after a successful discovery
-/

namespace GMP.Search.Cart

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal Quire Bindery Purse Phase

variable {X : Type} {lib : GMP.Search.Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m i j r l b c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {u v w : Node n m} {R : Probe.Rows}
  {T : Body n m} {f' : Chart n m} {q' : Change.Core} {o : Change.Order} {D : Tolls.Shelf GrowKey}
  {U W : City.Signal}

variable {hot : Bool} {L : List (Node n m)} {xs : List (Node n m)}
  {live : Node n m → Bool} {lev : Node n m → ℕ} {B' : District.Book}

variable {J J' : Shelf JoinKey} {D' : Shelf GrowKey} {a d h p p' : ℕ}

attribute [local irreducible] changeLow low Bindery.add trim

theorem changeLow_spec (a : Low lib E B V G s k t f q i D)
    (r : (machine G.matrix s).Ready (valid G.matrix s) k t)
    (first : (Core.lowerGrid G.matrix s k).First t (growKey h j))
    (done : (Core.lowerGrid G.matrix s k).act (growKey h j) t = .done T)
    (e : Move G s k t T f f' q q' o) :
    ∃ B' V' i' D' c, changeLow lib ((frame E k q' B V,i,D),o) =
      ((frame E k q' B' V',i',D'),c) ∧ Low lib E B' V' G s k T f' q' i' D' ∧
      c+700+hold lib E B' V' T (lowerPay G s k T D') ≤ hold lib E B V t (lowerPay G s k t D) := by
  have hs := a.book.archive.board.hs
  have ready := ((grow_law (law hs) k).advance r first done).1
  have arr := lower_arrivals r first done
  have date : Arrive.Date E t T V true k := Arrive.lower a.w.before a.w.date arr
  obtain ⟨B',V',c,g,b,d⟩ := Arrive.insert a.book date e
  have scan : Scan G s k t i D := a.w.scan
  obtain ⟨D',u,y,H,p⟩ := e.trim_lower hs scan.clean
  have z : Morning.Shift lib E B' G s k T (V',i,D') :=
    ⟨b.clock,d.idle rfl a.w.quiet,d.day.trans a.w.date,
      a.w.before.move e (Arrive.later date le_rfl (Nat.le_succ _) (by omega)) d.low,
      Scan.updated e arr scan H⟩
  have pay := Purse.upload e d p
  obtain ⟨Z,i',D'',l,x,s₁,h⟩ := low_spec b ready z
  exact ⟨_,_,_,_,_,changeLow_eq g y x,s₁,by omega⟩

end GMP.Search.Cart

/-!
# Resuming the upper selector after a successful contraction
-/

namespace GMP.Search.Cart

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal Quire Bindery Purse Phase

variable {X : Type} {lib : GMP.Search.Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m i j r l b c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {u v w : Node n m} {R : Probe.Rows}
  {T : Body n m} {f' : Chart n m} {q' : Change.Core} {o : Change.Order} {D : Tolls.Shelf GrowKey}
  {U W : City.Signal}

variable {hot : Bool} {L : List (Node n m)} {xs : List (Node n m)}
  {live : Node n m → Bool} {lev : Node n m → ℕ} {B' : District.Book}

variable {J J' : Shelf JoinKey} {D' : Shelf GrowKey} {a d h p p' : ℕ}

attribute [local irreducible] changeHigh high Bindery.add trim

theorem changeHigh_spec (a : High lib E B V G s k t f q J)
    (r : (machine G.matrix s).Grown (valid G.matrix s) k t)
    (v : J.1[J.2]? = some (joinKey h i j))
    (first : (Core.upperGrid G.matrix s k).First t (joinKey h i j))
    (done : (Core.upperGrid G.matrix s k).act (joinKey h i j) t = .done T)
    (e : Move G s k t T f f' q q' o) :
    ∃ B' V' J' c, changeHigh lib ((frame E k q' B V,J),o) =
      ((frame E k q' B' V',J'),c) ∧ High lib E B' V' G s k T f' q' J' ∧
      c+700+hold lib E B' V' T (upperPay G s k T J') ≤ hold lib E B V t (upperPay G s k t J) := by
  have hs := a.book.archive.board.hs
  have grown := ((join_law (law hs) k).advance r first done).1
  have h₀ := Phase.bound a.toRise v
  have today := (Phase.day a.toRise r h₀).date
  obtain ⟨h₁,arr⟩ := Arrive.upper_first a.wind r v first done
  have date := Arrive.upper a.book.archive e a.start today h₁ arr
  obtain ⟨B',V',c,g,b,d⟩ := Arrive.insert a.book date e
  obtain ⟨J',u,y,z,p⟩ := e.trim_upper hs a.wind.clean
  have w : Rise lib E B' V' G s k T f' q' J' :=
    ⟨b,d.day.trans a.date,
      a.start.move e (Arrive.later date (Nat.le_succ _) le_rfl (fun _ => rfl)) d.low,
      by rw [d.same]; exact a.wind.updated e arr y z,fun h => (h₀.not_ge h).elim⟩
  have pay := Purse.upload e d p
  obtain ⟨Z,J'',l,x,s₁,h⟩ := high_spec w grown
  exact ⟨_,_,_,_,changeHigh_eq g y x,s₁,by omega⟩

end GMP.Search.Cart

