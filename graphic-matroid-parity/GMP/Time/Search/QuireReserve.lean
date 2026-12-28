import GMP.Time.Search.QuireHit

/-!
# The exact lower prefix including the boundary between rounds
-/

namespace GMP.Search.Quire

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal

variable {X : Type} {lib : Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m h i j r l b c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {u v w : Node n m} {R : Probe.Rows}
  {T : Body n m} {f' : Chart n m} {q' : Change.Core} {o : Change.Order} {D : Tolls.Shelf GrowKey}
  {U W : City.Signal}

def Prefix (E : District.Config) (t : Body n m) (C : Stall.Marks) (k i : ℕ) :=
  ∀ j, C.L j ↔ ∃ x, Present t x ∧ x < atSlot k i ∧ Relay.name E.pitch x = j

namespace Prefix

variable {C' : Stall.Marks}

theorem empty (E : District.Config) (t : Body n m) {C : Stall.Marks}
    (e : C.L = fun _ => False) : Prefix E t C 0 0 := by
  intro j
  rw [e]
  exact iff_of_false id (by
    rintro ⟨x,_,lt,_⟩
    rw [Position.lt_iff,level_slot,slot_slot] at lt
    omega)

variable (p : Prefix E t C k i)
include p

theorem transfer (h : C'.L = C.L) : Prefix E t C' k i :=
  fun j => h.symm ▸ p j

theorem last (a : Archive E B G s t f q) (h : i < t.vl.size k) :
    Stall.Last C (Relay.name E.pitch (atSlot k i)) := by
  intro j e
  obtain ⟨x,v,l,rfl⟩ := (p j).mp e
  exact (name_strict (a.small v) (a.small (x:=atSlot k i) h)).mpr l

theorem next (h : i < t.vl.size k) :
    Prefix E t (C.set false (Relay.name E.pitch (atSlot k i))) k (i+1) := by
  intro j
  change C.L j ∨ j = Relay.name E.pitch (atSlot k i) ↔ _
  rw [p j]
  constructor
  · rintro (⟨x,v,l,rfl⟩|rfl)
    · exact ⟨_,v,l.trans (Position.lt_iff.mpr (.inr ⟨rfl,Nat.lt_succ_self _⟩)),rfl⟩
    exact ⟨atSlot k i,h,Position.lt_iff.mpr (.inr ⟨rfl,Nat.lt_succ_self _⟩),rfl⟩
  rintro ⟨x,v,l,rfl⟩
  have e : x ≤ atSlot k i := by
    rw [Position.le_iff,level_slot,slot_slot]
    rw [Position.lt_iff,level_slot,slot_slot] at l
    omega
  rcases e.lt_or_eq with e|e
  · exact .inl ⟨x,v,e,rfl⟩
  exact .inr (congrArg _ e)

theorem done (h : i = t.vl.size k) : Prefix E t C (k+1) 0 := by
  intro j
  rw [p j]
  constructor
  · rintro ⟨x,v,l,rfl⟩
    exact ⟨x,v,Position.lt_iff.mpr (.inl (Nat.lt_succ_of_le (level_mono l.le))),rfl⟩
  rintro ⟨x,v,l,rfl⟩
  refine ⟨x,v,?_,rfl⟩
  rw [Position.lt_iff,level_slot,slot_slot] at l ⊢
  by_cases same : level x = k
  · exact .inr ⟨same,by rwa [h,← same]⟩
  left
  omega

theorem move (e : Move G s h t T f f' q q' o) (after : Arrivals t T (fun a b => atSlot k i ≤ atSlot a b))
    (l : C'.L = C.L) : Prefix E T C' k i := by
  intro j
  rw [l,p j]
  constructor
  · rintro ⟨x,v,m,rfl⟩
    obtain ⟨u,r⟩ := v.exists
    exact ⟨x,VL.bound (e.slots r),m,rfl⟩
  rintro ⟨x,v,m,rfl⟩
  obtain ⟨u,r⟩ := v.exists
  exact ⟨x,VL.bound (after.prior r m.not_ge),m,rfl⟩

end Prefix

end GMP.Search.Quire

/-!
# Sufficient physical coverage on both sides of the scan
-/

namespace GMP.Search.Quire

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal

variable {X : Type} {lib : Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m h i j r l b c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {u v w : Node n m} {R : Probe.Rows}
  {T : Body n m} {f' : Chart n m} {q' : Change.Core} {o : Change.Order} {D : Tolls.Shelf GrowKey}
  {U W : City.Signal}

namespace Archive
variable (a : Archive E B G s t f q)
include a

omit a in theorem ends (e : Active (links G s t f) k x y) : Present t x ∧ Present t y := by
  obtain ⟨u,v,r,s,_⟩ := e.edge
  exact ⟨VL.bound r,VL.bound s⟩

theorem scale (e : Active (links G s t f) k x y) : k < E.bound :=
  e.height.1.trans (a.time (ends e).1)

theorem coverage (p : Prefix E t C (k+1) 0) :
    Coverage E B C (links G s t f) k where
  physical := a.physical C
  width := fun _ _ e => ⟨a.small (ends e).1,a.small (ends e).2⟩
  cross := by
    intro x y e
    have h := e.height
    exact a.cross e.edge ((p _).mpr ⟨y,(ends e).2,
      Position.lt_iff.mpr (.inl (by rw [level_slot]; omega)),rfl⟩)

theorem core : (config G.matrix s).Core t :=
  (bank G.matrix s).beforeChart.core _ (Change.ready a.ready.directory.ok)

theorem finds {N : Press.IDs} (r : (machine G.matrix s).Ready (valid G.matrix s) k t)
    (p : Prefix E t C k i) (d : Scan G s k t i D) (empty : suffix D = [])
    (hits : Mirror.Finds E B C (Relay.name E.pitch (atSlot k i)) N)
    (v : (machine G.matrix s).Free t k i j) : j+1 ∈ N := by
  have chart := a.ready.directory.physical
  have h := chart.touched a.core v
  have w : Present t (atSlot k i) := by
    obtain ⟨u,_,e,_⟩ := v
    exact VL.bound e
  apply hits.earliest _ ((a.hit w _).mpr h)
  intro b _ act old
  obtain ⟨x,l,slt,rfl⟩ := (p b).mp act
  have past := chart.physical a.core v ((a.hit l _).mp old)
  have later := r.free _ _ _ past
  rw [Position.lt_iff,level_slot,slot_slot] at slt
  obtain ⟨eq,lt⟩ := slt.resolve_left later.not_gt
  rw [eq] at past
  exact lt.not_ge (d.clear empty past)

end Archive

end GMP.Search.Quire

/-!
# Activation credit is released once per distinct name
-/

namespace GMP.Search.Quire

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal

variable {X : Type} {lib : Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m h i j r l b c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {u v w : Node n m} {R : Probe.Rows}
  {T : Body n m} {f' : Chart n m} {q' : Change.Core} {o : Change.Order} {D : Tolls.Shelf GrowKey}
  {U W : City.Signal}

open scoped Classical

noncomputable def lit (E : District.Config) (t : Body n m) (C : Stall.Marks) :=
  Finset.univ.filter (fun u => ∃ x, Read t x u ∧ C.L (Relay.name E.pitch x))

noncomputable def balance (E : District.Config) (t : Body n m) (C : Stall.Marks) :=
  2300000 * (Tree.capacity n m - (lit E t C).card)

theorem lit_iff : u ∈ lit E t C ↔ ∃ x, Read t x u ∧ C.L (Relay.name E.pitch x) := by
  simp [lit]

theorem cap (E : District.Config) (t : Body n m) (C : Stall.Marks) :
    (lit E t C).card < Tree.capacity n m := by
  have h := (lit E t C).card_le_univ
  rw [Names.width] at h
  unfold Tree.capacity
  omega

theorem budget (E : District.Config) (t : Body n m) (C : Stall.Marks) :
    balance E t C ≤ 2300000 * Tree.capacity n m :=
  Nat.mul_le_mul_left _ (Nat.sub_le ..)

variable {C' : Stall.Marks}

theorem same_balance (E : District.Config) (t : Body n m) (h : C'.L = C.L) :
    balance E t C' = balance E t C := by
  simp only [balance,lit,h]

theorem less_balance (E : District.Config) (e : Move G s k t T f f' q q' o)
    (h : C'.L = C.L) : balance E T C' ≤ balance E t C := by
  apply Nat.mul_le_mul_left
  apply Nat.sub_le_sub_left
  apply Finset.card_le_card
  intro u v
  obtain ⟨x,r,b⟩ := lit_iff.mp v
  exact lit_iff.mpr ⟨x,e.slots r,h.symm ▸ b⟩

theorem extra (r : q.Ready G s t f) (e : Present t x)
    (w : Stall.Last C (Relay.name E.pitch x))
    (q₀ : C' = C.set false (Relay.name E.pitch x)) :
    balance E t C' + 2300000 ≤ balance E t C := by
  subst C'
  let W := C.set false (Relay.name E.pitch x)
  have sub : lit E t C ⊆ lit E t W := by
    intro v h
    obtain ⟨y,v',l⟩ := lit_iff.mp h
    exact lit_iff.mpr ⟨y,v',Or.inl l⟩
  obtain ⟨u,atU⟩ := e.exists
  have s : lit E t C ⊂ lit E t W := by
    apply (Finset.ssubset_iff_of_subset sub).mpr
    refine ⟨u,lit_iff.mpr ⟨x,atU,Or.inr rfl⟩,?_⟩
    intro old
    obtain ⟨y,v,l⟩ := lit_iff.mp old
    obtain rfl := same r v atU
    exact (lt_irrefl _ (w _ l))
  have lt := Finset.card_lt_card s
  have b := cap E t W
  change balance E t W + _ ≤ _
  unfold balance
  omega

end GMP.Search.Quire

