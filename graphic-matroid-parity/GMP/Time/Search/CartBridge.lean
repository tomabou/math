import GMP.Time.Search.CartSelect

/-!
# Beginning a scan and switching to the opposite direction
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

def beginLow (lib : GMP.Search.Desk.Library X) (z : Frame X) : Run (Lower X) :=
  Cost.bind (City.fresh (Frame X) GrowKey z) fun v => low lib (v.1,0,v.2,0)

def beginHigh (lib : GMP.Search.Desk.Library X) (z : ℕ × Frame X) : Run (Upper X) :=
  Cost.bind (across lib z) fun w =>
  Cost.bind (City.fresh (Frame X) JoinKey w) fun v => high lib (v.1,v.2,0)

theorem fresh_low : Checked Bit (City.fresh (Frame X) GrowKey) :=
  City.fresh_checked (.scalar Schedule.lower.scalar)

theorem fresh_high : Checked Bit (City.fresh (Frame X) JoinKey) :=
  City.fresh_checked (.scalar Schedule.upper.scalar)

theorem beginLow_checked (lib : GMP.Search.Desk.Library X) : Checked Bit (beginLow lib) := by
  certify_cost [fresh_low (X:=X),low_checked lib]

theorem beginHigh_checked (lib : GMP.Search.Desk.Library X) : Checked Bit (beginHigh lib) := by
  certify_cost [across_checked lib,fresh_high (X:=X),high_checked lib]

attribute [local irreducible] low high across

theorem beginLow_spec (a : Before lib E B V G s k t f q)
    (r : (machine G.matrix s).Ready (valid G.matrix s) k t) :
    ∃ V' i' D' c, beginLow lib (frame E k q B V) = ((frame E k q B V',i',D'),c) ∧
      Low lib E B V' G s k t f q i' D' ∧
      c+hold lib E B V' t (lowerPay G s k t D') ≤ 23+hold lib E B V t (toll n m) := by
  have w : Morning.Shift lib E B G s k t (V,0,#[],0) :=
    ⟨a.book.clock,a.quiet,a.date,a.start,Scan.start ..⟩
  obtain ⟨V',i',D',c,e,g,p⟩ := low_spec a.book r w
  rw [empty_lower (z:=(#[],0)) rfl] at p
  refine ⟨V',i',D',3+c+1,?_,g,by omega⟩
  simp only [beginLow,Cost.bind,City.fresh,Cost.frame,Cost.newArray,e]

end GMP.Search.Cart

/-!
# All levels fit in the day radix, including saturated scans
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

theorem validRadix (a : Quire.Board E G s R) (p : Schedule.Compact n m) :
    Idle.ValidRadix E (Radix.radix n) := by
  have h : E.pitch ≤ 32*(2*n)^4 := by
    rw [mul_pow,a.pitch]
    have := p.capacity
    have := p.finite
    have := p.mpos
    omega
  refine ⟨Radix.pos n,?_,?_⟩
  · rw [a.limit]
    exact lt_of_le_of_lt (Nat.pow_le_pow_left h 2) (Radix.enough n)
  rw [a.limit,a.pitch,a.size]
  nlinarith

theorem rise (a : Low lib E B V G s k t f q i D)
    (g : (machine G.matrix s).Grown (valid G.matrix s) k t)
    (e : Idle.Change lib E B V V' k r c) :
    Rise lib E B V' G s k t f q (#[],0) ∧ suffix D = [] := by
  obtain ⟨empty,done⟩ := a.w.scan.finished g a.stop
  refine ⟨⟨⟨a.book.archive,e.clock,a.book.space⟩,e.day,(a.w.before.done done).transfer e.low,
    ?_,e.quiet⟩,empty⟩
  rcases lt_or_ge k E.bound with h|h
  · rw [e.zero h]
    exact Wind.start ..
  exact ⟨Open.empty _,fun _ u => by contradiction,
    fun _ _ live => (h.not_gt (a.book.archive.scale live)).elim⟩

def budget (n : ℕ) := 2*Calendar.fee (Radix.radix n)+200

end GMP.Search.Cart

/-!
# Crossing the even day and exposing the next odd-day frontier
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

attribute [local irreducible] high across

theorem beginHigh_spec (p : Schedule.Compact n m)
    (a : Low lib E B V G s k t f q i D)
    (g : (machine G.matrix s).Grown (valid G.matrix s) k t) :
    ∃ V' J' c, beginHigh lib (Radix.radix n,frame E k q B V) = ((frame E k q B V',J'),c) ∧
      High lib E B V' G s k t f q J' ∧
      c+hold lib E B V' t (upperPay G s k t J') ≤
        90 + 2*Calendar.fee (Radix.radix n) + hold lib E B V t (lowerPay G s k t D) := by
  obtain ⟨U,d,e,z⟩ := Idle.advance_spec a.book.clock a.w.quiet
    (validRadix a.book.archive.board p) a.w.date
  have y := Purse.next z t (toll n m)
  obtain ⟨w,empty⟩ := rise a g z
  obtain ⟨V',J',c,h,h',u⟩ := high_spec w g
  rw [empty_upper (z:=(#[],0)) rfl] at u
  have eq := across_eq (q:=q) (B:=B) e
  refine ⟨V',J',d+1+(3+c+1)+1,?_,h',?_⟩
  · simp only [beginHigh,Cost.bind,City.fresh,Cost.frame,Cost.newArray,eq,h]
  rw [empty_lower empty]
  omega

end GMP.Search.Cart

