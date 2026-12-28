import GMP.Time.Search.MorningExact

/-!
# One lower activation delivers all newly exposed targets
-/

namespace GMP.Search.Morning

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal Quire

variable {X : Type} {lib : Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m h i j r l b c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {u v w : Node n m} {R : Probe.Rows}
  {T : Body n m} {f' : Chart n m} {q' : Change.Core} {o : Change.Order} {D : Tolls.Shelf GrowKey}
  {U W : City.Signal}

structure Shift (lib : Desk.Library X) (E : District.Config) (B : District.Book)
    (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m) (k : ℕ)
    (t : Body n m) (z : State X) : Prop where
  clock : Calendar.OK lib E B z.1
  quiet : z.1.quiet
  date : z.1.d = Idle.date E k
  before : Prefix E t z.1.C k z.2.1
  scan : Scan G s k t z.2.1 z.2.2

noncomputable def budget (lib : Desk.Library X) (E : District.Config) (B : District.Book)
    (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m) (k : ℕ)
    (t : Body n m) (z : State X) :=
  Calendar.funds lib E B z.1 + Quire.balance E t z.1.C + lowerPay G s k t z.2.2

def Done (t : Body n m) (k : ℕ) (z : State X) :=
  suffix z.2.2 = [] → z.2.1 = t.vl.size k

theorem activate (a : Archive E B G s t f q)
    (w : Shift lib E B G s k t (V,i,D)) (v : i < t.vl.size k) (e : Read t (atSlot k i) u) :
    ∃ U V' N c h,
      District.raw U = Relay.name E.pitch (atSlot k i) ∧
      read (Turns.fields E,(k,q),i) = (Frost.setup E U,h) ∧ h ≤ 33 ∧
      Calendar.wake lib (Frost.setup E U,V.data) = ((V'.data,N),c) ∧
      Calendar.Wake lib E B V V' (Relay.name E.pitch (atSlot k i)) N c ∧
      balance E t V'.C + 2300000 ≤ balance E t V.C := by
  obtain ⟨j,g⟩ := a.data.current e
  have early := w.before.last a v
  have bound : V.d ≤ 2*k := by
    have day : V.d = Idle.date E k := w.date
    unfold Idle.date at day
    omega
  obtain ⟨V',N,c,h,z⟩ := Calendar.wake_spec w.clock w.quiet g (name_pos E _) early bound
  obtain ⟨l,r,p⟩ := read_spec a.ready e E j
  exact ⟨_,_,_,_,_,rfl,r,p,h,z,extra a.ready e.has early z.marks⟩

theorem advanced (w : Shift lib E B G s k t (V,i,D)) (v : i < t.vl.size k)
    {N : Array ℕ} {A : Array GrowKey}
    (e : Calendar.Wake lib E B V V' (Relay.name E.pitch (atSlot k i)) N c)
    (s' : Scan G s k t (i+1) (A,0)) :
    Shift lib E B G s k t (V',i+1,A,0) :=
  ⟨e.ok,e.quiet,e.day.trans w.date,(w.before.next v).transfer (congrArg Stall.Marks.L e.marks),s'⟩

end GMP.Search.Morning

/-!
# Charging all work to the woken slot and the output produced
-/

namespace GMP.Search.Morning

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal Quire

variable {X : Type} {lib : Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m h i j r l b c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {u v w : Node n m} {R : Probe.Rows}
  {T : Body n m} {f' : Chart n m} {q' : Change.Core} {o : Change.Order} {D : Tolls.Shelf GrowKey}
  {U W : City.Signal}

theorem proceed (a : Archive E B G s t f q)
    (r : (machine G.matrix s).Ready (valid G.matrix s) k t)
    (w : Shift lib E B G s k t (V,i,D)) (h : D.2 = D.1.size) (v : i < t.vl.size k) :
    ∃ V' A c, step lib (encode E k q (V,i,D)) = ((encode E k q (V',i+1,A,0),false),c) ∧
      Shift lib E B G s k t (V',i+1,A,0) ∧
      c+4 + budget lib E B G s k t (V',i+1,A,0) ≤ budget lib E B G s k t (V,i,D) := by
  have empty : suffix D = [] := (Tolls.right _ _ h.le).mpr h
  have vis : Present t (atSlot k i) := v
  obtain ⟨u,slot⟩ := vis.exists
  obtain ⟨U,V',N,c,d,u₀,code,hc,aw,ok,credit⟩ := activate a w v slot
  have o : Relay.ordinal E.pitch (District.raw U) = i := by
    rw [u₀,Relay.ordinal_name (a.small vis),slot_slot]
  have scan : Scan G s k t i D := w.scan
  obtain ⟨A,j,low,s',b⟩ := scan.load a.board.hs a.ready empty v o
    (fun _ f => a.finds r w.before scan empty ok.hits f)
  have put := load_eq D a.board.size code aw low
  refine ⟨_,_,_,next a.ready h v put,advanced w v ok s',?_⟩
  have := ok.paid
  simp only [budget,empty_lower empty]
  omega

end GMP.Search.Morning

/-!
# Termination, validity and cost of the complete lower search
-/

namespace GMP.Search.Morning

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal Quire

variable {X : Type} {lib : Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m h i j r l b c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {u v w : Node n m} {R : Probe.Rows}
  {T : Body n m} {f' : Chart n m} {q' : Change.Core} {o : Change.Order} {D : Tolls.Shelf GrowKey}
  {U W : City.Signal}

theorem round (lib : Desk.Library X) (a : Archive E B G s t f q)
    (r : (machine G.matrix s).Ready (valid G.matrix s) k t) :
    Cycle.Round (step lib) (encode E k q) (fun z => t.vl.size k - z.2.1)
      (budget lib E B G s k t) (Shift lib E B G s k t) (Done t k) 12 where
  next := by
    rintro ⟨V,i,D⟩ w
    have h : D.2 ≤ D.1.size := w.scan.clean.bound
    rcases h.lt_or_eq with h' | h'
    · left
      refine ⟨_,_,early lib E k q V i h',w,?_,?_⟩
      · intro e
        exact False.elim (h'.ne ((Tolls.right _ _ h).mp e))
      exact Nat.add_le_add_right (by decide) _
    have b : i ≤ t.vl.size k := w.scan.bound
    rcases b.lt_or_eq with b'|b'
    · obtain ⟨V',A,c,e,g,p⟩ := proceed a r w h' b'
      exact .inr ⟨_,_,e,g,by dsimp only; omega,p⟩
    exact .inl ⟨_,_,finish lib E V a.ready h' b',w,fun _ => b',le_rfl⟩

theorem spec (a : Archive E B G s t f q)
    (r : (machine G.matrix s).Ready (valid G.matrix s) k t)
    (w : Shift lib E B G s k t (V,i,D)) :
    ∃ V' i' D' c, run lib (encode E k q (V,i,D)) = (encode E k q (V',i',D'),c) ∧
      Shift lib E B G s k t (V',i',D') ∧ (suffix D' = [] → i' = t.vl.size k) ∧
      c + budget lib E B G s k t (V',i',D') ≤
        18 + budget lib E B G s k t (V,i,D) := by
  have rank : t.vl.size k - i < (fuel (encode E k q (V,i,D))).1 := by
    rw [fuel_eq a.ready]
    exact Nat.lt_succ_of_le (Nat.sub_le ..)
  have cost : (fuel (encode E k q (V,i,D))).2 ≤ 4 := by rw [fuel_eq a.ready]
  obtain ⟨⟨V',i',D'⟩,c,e,g,b,p⟩ :=
    (round lib a r).finish (check:=fuel) (bound:=4) _ w rank cost
  exact ⟨_,_,_,_,e,g,b,p⟩

end GMP.Search.Morning

