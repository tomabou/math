import GMP.Time.Search.PurseFlow

/-!
# Calendar states at the two phase boundaries
-/

namespace GMP.Search.Phase

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal Quire Bindery Purse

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

structure Before (lib : GMP.Search.Desk.Library X) (E : District.Config) (B : District.Book)
    (V : Calendar.Clock X) (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m)
    (k : ℕ) (t : Body n m) (f : Chart n m) (q : Change.Core) : Prop where
  book : Arrive.Ready lib E B V G s t f q
  quiet : V.quiet
  date : V.d = Idle.date E k
  start : Prefix E t V.C k 0

structure Low (lib : GMP.Search.Desk.Library X) (E : District.Config) (B : District.Book)
    (V : Calendar.Clock X) (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m)
    (k : ℕ) (t : Body n m) (f : Chart n m) (q : Change.Core)
    (i : ℕ) (D : Shelf GrowKey) : Prop where
  book : Arrive.Ready lib E B V G s t f q
  w : Morning.Shift lib E B G s k t (V,i,D)
  stop : suffix D = [] → i = t.vl.size k

structure Rise (lib : GMP.Search.Desk.Library X) (E : District.Config) (B : District.Book)
    (V : Calendar.Clock X) (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m)
    (k : ℕ) (t : Body n m) (f : Chart n m) (q : Change.Core) (J : Shelf JoinKey) : Prop where
  book : Arrive.Ready lib E B V G s t f q
  date : V.d = Idle.date E (k+1)
  start : Prefix E t V.C (k+1) 0
  wind : Wind G s k t f E.pitch V.x J
  idle : E.bound ≤ k → V.quiet

structure High (lib : GMP.Search.Desk.Library X) (E : District.Config) (B : District.Book)
    (V : Calendar.Clock X) (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m)
    (k : ℕ) (t : Body n m) (f : Chart n m) (q : Change.Core) (J : Shelf JoinKey)
    : Prop extends Rise lib E B V G s k t f q J where
  stop : suffix J = [] → V.quiet

theorem origin {P : Wire.Batch} (init : City.Empty E.a B.Z P)
    (b : Calendar.Boot lib E B V P d) (e : ∀ W, ¬B.U W) (z : B.clock = 1)
    (a : Quire.Board E G s q.data.rows) (r : q.Ready G s (initial G.matrix s) Physical.unit) :
    let A := Tags.roots (config G.matrix s)
    ∃ B' V' c, Origin.run lib (A,desk E B V q) = ((A,desk E B' V' q),c) ∧
      Before lib E B' V' G s 0 (initial G.matrix s) Physical.unit q ∧
      d+c+hold lib E B' V' (initial G.matrix s) (toll n m) ≤ startFee lib E n m P := by
  have empty : V.C.L = fun _ => False := by rw [b.clear]; rfl
  obtain ⟨B',V',c,run,u,w⟩ := Origin.spec a r b.ok e z empty
  refine ⟨_,_,_,run,⟨u,w.idle rfl b.quiet,w.day.trans ?_,
    Prefix.empty E _ (w.low.trans empty)⟩,Purse.beginDay init b w _⟩
  simp [b.day,Idle.date]

end GMP.Search.Phase

/-!
# Complete and exhausted priority lists
-/

namespace GMP.Search.Phase

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal Quire Bindery Purse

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

theorem day (a : Rise lib E B V G s k t f q J)
    (g : (machine G.matrix s).Grown (valid G.matrix s) k t) (h : k < E.bound) :
    Day lib E B V G s k t f q := by
  have d := a.date
  unfold Idle.date at d
  exact ⟨a.book.archive.board.hs,a.book.archive.ready,g,a.book.clock,by omega,
    a.book.archive.coverage a.start⟩

theorem bound (a : Rise lib E B V G s k t f q J)
    (e : J.1[J.2]? = some (joinKey h i j)) : k < E.bound :=
  a.book.archive.scale (active_of_live (h:=h) (i:=i) (j:=j) a.book.archive.ready
    (a.wind.clean.head e))

theorem discovery (a : Low lib E B V G s k t f q i D)
    (r : (machine G.matrix s).Ready (valid G.matrix s) k t) :
    Nonempty (Grow.Window (machine G.matrix s) t k (suffix D)) :=
  grow_window (law a.book.archive.board.hs) r (a.w.scan.offered a.stop)

theorem contact (a : High lib E B V G s k t f q J)
    (g : (machine G.matrix s).Grown (valid G.matrix s) k t) :
    Nonempty (Window (links G s t f) k (suffix J)) := by
  apply join_window a.book.archive.board.hs g a.book.archive.ready
  apply a.wind.listed a.book.archive.ready
  intro empty
  rcases lt_or_ge k E.bound with v|v
  · exact (day a.toRise g v).done a.wind (a.stop empty) empty
  exact fun _ _ e => v.not_gt (a.book.archive.scale e)

theorem advance (a : High lib E B V G s k t f q J)
    (r : (machine G.matrix s).Ready (valid G.matrix s) (k+1) t) :
    Before lib E B V G s (k+1) t f q ∧ suffix J = [] :=
  ⟨⟨a.book,a.stop (a.wind.finished r),a.date,a.start⟩,a.wind.finished r⟩

end GMP.Search.Phase

/-!
# The physical calendar and the two selectors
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

abbrev Box (X : Type) := Coffer.Header × Coffer.Data X
abbrev Frame (X : Type) := Station (Box X)
abbrev Lower (X : Type) := Frame X × ℕ × Shelf GrowKey
abbrev Upper (X : Type) := Frame X × Shelf JoinKey

def box (E : District.Config) (B : District.Book) (V : Calendar.Clock X) : Box X :=
  (Coffer.header E,Coffer.data E B V)

def frame (E : District.Config) (k : ℕ) (q : Change.Core)
    (B : District.Book) (V : Calendar.Clock X) : Frame X :=
  ((k,q),box E B V)

def low (lib : GMP.Search.Desk.Library X) (z : Lower X) : Run (Lower X) :=
  let F := z.1.2
  Cost.bind (Cost.frame (Morning.run lib)
    ((F.1,F.2.1,F.2.2.1),Coffer.fields F.1,z.1.1,F.2.2.2,z.2)) fun v =>
  ret ((v.2.2.1,v.1.1,v.1.2.1,v.1.2.2,v.2.2.2.1),v.2.2.2.2)

def high (lib : GMP.Search.Desk.Library X) (z : Upper X) : Run (Upper X) :=
  let F := z.1.2
  let h := Coffer.fields F.1
  Cost.branch (Cost.lt z.1.1.1 h.1.2)
    (fun _ =>
      Cost.bind (Cost.frame (Turns.run lib)
        ((F.1,F.2.1,F.2.2.1),h,z.1.1,F.2.2.2,z.2)) fun v =>
      ret ((v.2.2.1,v.1.1,v.1.2.1,v.1.2.2,v.2.2.2.1),v.2.2.2.2))
    (fun _ => ret z)

def across (lib : GMP.Search.Desk.Library X) (z : ℕ × Frame X) : Run (Frame X) :=
  let F := z.2.2
  Cost.bind (Cost.frame (Idle.advance lib)
    ((z.2.1,F.1,F.2.1,F.2.2.1),((z.2.1.1,z.1),Coffer.fields F.1),F.2.2.2)) fun v =>
  ret (v.1.1,v.1.2.1,v.1.2.2.1,v.1.2.2.2,v.2)

theorem low_checked (lib : GMP.Search.Desk.Library X) : Checked Bit (low lib) := by
  unfold low Coffer.fields
  certify_cost [Morning.checked lib]

theorem high_checked (lib : GMP.Search.Desk.Library X) : Checked Bit (high lib) := by
  unfold high Coffer.fields
  certify_cost [Turns.checked lib]

theorem across_checked (lib : GMP.Search.Desk.Library X) : Checked Bit (across lib) := by
  unfold across Coffer.fields
  certify_cost [Idle.advance_checked lib]

end GMP.Search.Cart

/-!
# Executed selectors retain the numerical core and routing graph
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

attribute [local irreducible] Morning.run Turns.run Idle.advance

theorem fields (E : District.Config) : Coffer.fields (Coffer.header E) = Turns.fields E := rfl

theorem low_eq
    (g : Morning.run lib (Morning.encode E k q (V,i,D)) = (Morning.encode E k q (V',j,D'),c)) :
    low lib (frame E k q B V,i,D) = ((frame E k q B V',j,D'),c+1) := by
  simp only [Morning.encode] at g
  simp only [low,frame,box,Coffer.data,fields,Cost.frame,Cost.bind,ret,g,add_zero]

theorem high_eq (l : k < E.bound)
    (g : Turns.run lib (Turns.encode E k q (V,J)) = (Turns.encode E k q (V',J'),c)) :
    high lib (frame E k q B V,J) = ((frame E k q B V',J'),1+(c+0+1)+1) := by
  simp only [Turns.encode] at g
  have d : (Turns.fields E).1.2 = E.bound := rfl
  simp only [high,frame,box,Coffer.data,fields,d,Cost.branch,Cost.lt,decide_eq_true l,ite_true,
    Cost.frame,Cost.bind,ret,g]

theorem high_last (l : E.bound ≤ k) (lib : GMP.Search.Desk.Library X) (V : Calendar.Clock X) :
    high lib (frame E k q B V,J) = ((frame E k q B V,J),2) := by
  have d : (Turns.fields E).1.2 = E.bound := rfl
  simp only [high,frame,box,Coffer.data,fields,d,Cost.branch,Cost.lt,decide_eq_false l.not_gt,
    Bool.false_eq_true,ite_false,ret]

theorem across_eq
    (g : Idle.advance lib (Idle.input E k r V) = (V'.data,c)) :
    across lib (r,frame E k q B V) = (frame E k q B V',c+1) := by
  simp only [Idle.input] at g
  simp only [across,frame,box,Coffer.data,fields,Cost.frame,Cost.bind,ret,g,add_zero]

end GMP.Search.Cart

/-!
# Selection preserves the complete registration and joined charge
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

attribute [local irreducible] low high

theorem low_spec (h : Arrive.Ready lib E B V G s t f q)
    (r : (machine G.matrix s).Ready (valid G.matrix s) k t)
    (w : Morning.Shift lib E B G s k t (V,i,D)) :
    ∃ V' i' D' c, low lib (frame E k q B V,i,D) = ((frame E k q B V',i',D'),c) ∧
      Low lib E B V' G s k t f q i' D' ∧
      c+hold lib E B V' t (lowerPay G s k t D') ≤ 19 + hold lib E B V t (lowerPay G s k t D) := by
  obtain ⟨V',i',D',c,e,v,y,b⟩ := Morning.spec h.archive r w
  have := Purse.low b
  exact ⟨_,_,_,_,low_eq e,⟨⟨h.archive,v.clock,h.space⟩,v,y⟩,by omega⟩

theorem high_spec (h : Rise lib E B V G s k t f q J)
    (g : (machine G.matrix s).Grown (valid G.matrix s) k t) :
    ∃ V' J' c, high lib (frame E k q B V,J) = ((frame E k q B V',J'),c) ∧
      High lib E B V' G s k t f q J' ∧
      c+hold lib E B V' t (upperPay G s k t J') ≤ 35 + hold lib E B V t (upperPay G s k t J) := by
  rcases lt_or_ge k E.bound with v|v
  · obtain ⟨V',J',c,e,d,y,l,z,b⟩ := Turns.spec (day h g v) h.wind h.book.archive.board.size
    have a : V'.d = Idle.date E (k+1) := by rw [d.date,Idle.date]; omega
    have o := Purse.high (t:=t) l b
    exact ⟨_,_,_,high_eq v e,⟨⟨⟨h.book.archive,d.clock,h.book.space⟩,a,h.start.transfer l,y,
      fun v' => (v.not_ge v').elim⟩,z⟩,by omega⟩
  exact ⟨_,_,_,high_last v lib V,⟨h,fun _ => h.idle v⟩,by omega⟩

end GMP.Search.Cart

