import NR53.AlarmFront
import NR53.AlarmDelay
import NR53.AlarmContacts
import NR53.AlarmFrameCells

/-! For every positive step the cheaper contact scan agrees with the full scalar inspection in Front.ticks. The table in this statement is mathematical and need only have a paid cell reader. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm
open Finset

section
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j r s t w c l d : ℕ}
variable {h : ℕ} {b b' : Bool}
variable {u : Plan} {z : Banks} {P : Clocks} {K : Keys} {x y : Addr}
variable {D D' : ℤ} {r₀ : Addr → Bool}
variable {f : Result} {a₀ : Record} {L : Keys}
open NR53.Front
variable {a : Drive F}

def frontBlocks (u : Plan) (a : Drive F) := blocks u (frontTable a)

theorem ticks_positive (e : shape u a) (l : 0 < ticks a (rootMap a)) :
    Open u (frontPrice a) (frontSpeed a) (frontTable a) :=
  open_of_unit (((ticks_rectangle (d:=1) e).mp l).2)

theorem Found.ticks (v : Found u P K z (frontBlocks u a) (2*(deadline a:ℤ)) f k)
    (e : shape u a) (s₀ : Synced u P K t (frontPrice a) (frontSpeed a))
    (l : 0 < Front.ticks a (rootMap a)) :
    duration f = Front.ticks a (rootMap a) := by
  have m (d) : d ≤ duration f ↔ d ≤ Front.ticks a (rootMap a) :=
    (v.rectangle s₀ (ticks_positive e l) (deadline_le a) d).trans (ticks_rectangle e).symm
  exact le_antisymm ((m _).mp le_rfl) ((m _).mpr le_rfl)

theorem found_fast {u : X → Plan} {x : I → X} {a : I → Drive F}
    {P : I → Clocks} {K : I → Keys} {t : I → ℕ} {z : I → Banks}
    (l : Fixed F u) (s : ∀ i, Sized (u (x i))) (w : ∀ i, Fits (u (x i)) (T i))
    (e : ∀ i, shape (u (x i)) (a i))
    (c : ∀ i, Synced (u (x i)) (P i) (K i) (t i) (frontPrice (a i)) (frontSpeed (a i)))
    (b : ∀ i, Both (u (x i)) (P i) (K i) (z i))
    (m : ∀ i, Room (u (x i)) (P i) (deadline (a i)))
    (r : ∀ i, 0 < ticks (a i) (rootMap (a i)))
    (y : Reader F x u (fun i => frontBlocks (u (x i)) (a i)) T) :
    ∃ (f : I → Result) (k : I → ℕ),
      (∀ i, Found (u (x i)) (P i) (K i) (z i) (frontBlocks (u (x i)) (a i))
        (2*(deadline (a i):ℤ)) (f i) (k i)) ∧
      Paid F (fun i => (x i,z i,deadline (a i)))
        (fun i => (ticks (a i) (rootMap (a i)),f i)) (fun i => scanCost (k i) (T i)) := by
  obtain ⟨f,k,h,p⟩ := y.examine l s w b m (fun _ => le_rfl)
  have B : Budget (fun i => scanCost (k i) (T i)) :=
    fun i => one_le_mul_of_one_le_of_one_le (by simp) (w i).one
  have v := Fixed.var (F:=F) (X:=X × Banks × ℕ)
  have q := (v.fst.pair (v.snd.fst.pair (v.snd.snd.asInt.plus v.snd.snd.asInt)))
  have j := ((q.paid (fun i => (x i,z i,deadline (a i))) B).congr
    (f:=fun i => (x i,z i,2*(deadline (a i):ℤ))) (fun i => by simp [two_mul])).seq p
  exact ⟨f,k,h,((j.thenFixed (fixed_duration Fixed.var) B).congr
    (fun i => (h i).ticks (e i) (c i) (r i))).pair j⟩

/-! Parity at an actual numerical root follows from Scene.falls. If both axes fall, they share the base price parity. Otherwise the doubled time is visibly even. -/
section
open Skew Skew.Hubs
variable {U H : Type} [Fintype U] {M : Family F (Fin n) U} {R : Hubs M H}

section
variable {Q V : Axis}

def Common (u : Plan) (Q V : Axis) (p : ℤ) :=
  ∀ b j, j < sources u b → V b j = -1 → Q b j % 2 = p % 2

theorem common_front (w : OnRoot R a) (e : shape u a) :
    Common u (frontPrice a) (frontSpeed a) a.2.1 := by
  intro b j m l
  unfold frontSpeed at l
  unfold frontPrice
  split
  · rfl
  next g =>
    rw [ite_eq_right g] at l
    have s : j < n := by
      cases b
      · exact m.trans_eq (e.2.trans w.data.length)
      · have : j < a.1.1.1.2 + 1 := m.trans_eq e.1
        have : j ≠ a.1.1.1.2 := fun t => g ⟨rfl,t⟩
        exact (show j < a.1.1.1.2 by omega).trans_le w.data.bound
    classical
    let : Fintype H := Fintype.ofSurjective R.ofAxis (fun k => ⟨_,R.own k⟩)
    obtain ⟨A,d,c⟩ := w.guide
    have t : d.velocity ⟨j,s⟩ = -1 := (c.speed _).symm.trans l
    exact w.scene.falls d ((d.falls _).mp t)

theorem Synced.even (s₀ : Synced u P K t Q V) {p : ℤ}
    (c : Common u Q V p) (r : registered u P K x) : Even (alarm u P K x) := by
  obtain ⟨l,m,g⟩ := s₀.decode_key r
  rw [g,stampAt,doubled]
  split
  · exact ⟨_,two_mul _⟩
  next h =>
    have z := (s₀.rates.pair l).2
    have t := m.2
    have b : V (!x.1) x.2.1 = -1 := by
      unfold Rate at z
      unfold slope at h t
      omega
    have k := c x.1 _ l.1 m.1
    have f := c _ _ l.2 b
    exact ⟨slackAt Q x / 2,by unfold slackAt;omega⟩

end

/-! One concrete positive movement. The returned banks represent the advanced prices. All equalities are supplied before part filtering, even for axes whose tested matrix cell vanishes. -/
abbrev Jump := ℕ × Banks × Record
def advanceResult (p : ℕ × Result) : Jump :=
  (p.1,elapseBoth p.2.2.1 p.1,p.2.2.2)
def delta (a : Drive F) := ticks a (rootMap a)

structure Prepared (u : Plan) (a : Drive F) (P : Clocks) (K : Keys)
    (z : Banks) (t : ℕ) : Prop where
  dims : shape u a
  setup : Sized u
  space : Room u P (deadline a)
  tables : Both u P K z
  clocks : Synced u P K t (frontPrice a) (frontSpeed a)
  parity : Common u (frontPrice a) (frontSpeed a) a.2.1
  pos : 0 < delta a

structure Moved (u : Plan) (a : Drive F) (P : Clocks) (K : Keys)
    (t : ℕ) (r : Jump) (k : ℕ) : Prop where
  correct : r.1 = delta a
  distinct : Alarm.distinct r.2.2
  short : r.2.2.1 ≤ k
  ties : ∀ j i, (∃ b, listed r.2.2 (directed b j i)) ↔
    Touch u (frontPrice a) (frontSpeed a) r.1 j i
  next : ∃ L, Both u (laterBoth P r.1) L r.2.1 ∧
    (stock u L).card + k = (stock u K).card ∧
    Synced u (laterBoth P r.1) L (t+r.1)
      (flow (frontPrice a) (frontSpeed a) r.1) (frontSpeed a)

theorem Prepared.advance (q : Prepared u a P K z t)
    (v : Found u P K z (frontBlocks u a) (2*(deadline a:ℤ)) f k) :
    Moved u a P K t (advanceResult (delta a,f)) k := by
  have e : f.1 = 2*(delta a:ℤ) := by
    rw [v.twice (fun _ r _ _ => q.clocks.even q.parity r),v.ticks q.dims q.clocks q.pos]
    rfl
  exact ⟨rfl,v.unique,v.length,fun _ _ => v.contact q.clocks e q.pos,v.persist q.clocks e⟩

theorem fixed_advanced : Fixed F advanceResult := by
  have v := Fixed.var (F:=F) (X:=ℕ × Result)
  exact v.fst.pair ((fixed_elapseBoth v.snd.snd.fst v.fst).pair v.snd.snd.snd)

end

end

/-! Combine an entry program with the two numerical clocks. The time bound is proportional to one plus the actual count of discarded keys. The returned state can be used for subsequent changes of velocity. -/
section
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j h r s t w c l d : ℕ}
variable {x : I → X} {u : X → Plan} {R : I → Addr → Bool}
variable {h₁ k₁ : I → ℕ} {P : I → Clocks} {K : I → Keys} {z : I → Banks} {D : I → ℤ} {f : I → Result}
variable {a : I → Front.Drive F} {A : I → Grid F} {t : I → ℕ}

def Agrees (u : Plan) (a : Front.Drive F) (A : Grid F) :=
  ∀ j < rows u, ∀ i < cols u, A j i = 0 ↔ frontTable a j i = 0

theorem Agrees.blocks {u : Plan} {a : Front.Drive F} {v : Grid F} (e : Agrees u a v) :
    Alarm.blocks u v = frontBlocks u a := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [blocks_iff,frontBlocks,blocks_iff]
  refine and_congr_right fun l => ?_
  exact not_congr (e _ (legal_iff.mp l).1 _ (legal_iff.mp l).2)

theorem episode (l : Fixed F u) (w : ∀ i, Fits (u (x i)) (T i))
    (p : ∀ i, Prepared (u (x i)) (a i) (P i) (K i) (z i) (t i))
    (y : Held.Cells x (fun i => rows (u (x i))) (fun i => cols (u (x i))) A T)
    (e : ∀ i, Agrees (u (x i)) (a i) (A i)) :
    ∃ (r : I → Jump) (k : I → ℕ),
      (∀ i, Moved (u (x i)) (a i) (P i) (K i) (t i) (r i) (k i)) ∧
      Paid F (fun i => (x i,z i,deadline (a i))) r
        (fun i => scanCost (k i) (T i)) := by
  have h := read_cells l y
  rw [show (fun i => blocks (u (x i)) (A i)) =
      (fun i => frontBlocks (u (x i)) (a i)) from funext fun i => (e i).blocks] at h
  obtain ⟨f,k,r,v⟩ := found_fast (P:=P) (K:=K) (t:=t) (z:=z) (a:=a) l
    (fun i => (p i).setup) w (fun i => (p i).dims) (fun i => (p i).clocks)
    (fun i => (p i).tables) (fun i => (p i).space) (fun i => (p i).pos) h
  exact ⟨fun i => advanceResult (delta (a i),f i),k,fun i => (p i).advance (r i),
    v.thenFixed fixed_advanced (fun i =>
      one_le_mul_of_one_le_of_one_le (by simp) (w i).one)⟩

/-! A single program for a certified episode with a live low-rank board. The board, routing, and tree handles suffice. No materialized contact matrix, motion table, or future contact list is input. -/
theorem live {g : X → Routing} {v : X → Held.Frame F}
    (l : Fixed F u) (q : Fixed F g) (j : Fixed F v) (w : ∀ i, Fits (u (x i)) (T i))
    (p : ∀ i, Prepared (u (x i)) (a i) (P i) (K i) (z i) (t i))
    (o : ∀ i, Held.Stored (v (x i)) (k₁ i))
    (m : ∀ i, (k₁ i:ℝ) ≤ T i)
    (r : ∀ i, WithinBoard (u (x i)) (g (x i)) (v (x i)).1.2)
    (e : ∀ i, Agrees (u (x i)) (a i) (routed (g (x i)) (Held.now (v (x i))))) :
    ∃ (r : I → Jump) (k : I → ℕ),
      (∀ i, Moved (u (x i)) (a i) (P i) (K i) (t i) (r i) (k i)) ∧
      Paid F (fun i => (x i,z i,deadline (a i))) r
        (fun i => scanCost (k i) (T i)) :=
  episode l w p (live_cells q j o r (fun i => (w i).one) m) e

end

end NR53.Alarm
