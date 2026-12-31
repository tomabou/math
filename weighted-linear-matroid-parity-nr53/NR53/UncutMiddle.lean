import NR53.UncutTotals
import NR53.MassDebit
import NR53.MassSchedule

/-! The exact position of a bulk transfer in the two emitted segments. The support is a class of the incoming partition, clipped at the physical row or column dimension. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {o : H → Prop} {t : ℕ}
variable [Fintype U] {E : R.Resolution}
variable [DecidableEq F] {z : Cabinet F} {f : Grid F} {b₀ m : ℕ}
namespace Uncut
open Front.Look
variable {v₀ : Held.Frame F} {b₁ : Pocket F} {w : Look R z P}
  {X : Type} {j₀ : ℕ}
open Held.Online Held.Online.Sweep
variable {d e : Held.Offset F} {α : Fin n → Fin n} {g₀ : Fin n → F}
  {v₁ : Held.Frame F} {r₀ : Tops F} {t₀ : ℕ}
open Held.Online.Flex
variable {p₀ u₀ : Mem ℕ} {g₁ : Mem Bool}
open Bands
variable {β : Fin n → Fin n} {slot : Mem ℕ}
open Held.Online.Flex.Mass
open Stages
open Windows.Pending (span)
variable {J : Issuer F} {Q S : Tape F} {l k₀ fee : ℕ}
variable {a₀ : Batch R z P} {i₀ i₁ : ℕ} {q q' : Command F} {g : Mem Bool}

def Batch.core (e : Batch R z P) := control z e.source e.pocket
def Batch.splitAt (e : Batch R z P) := leading e.core + stops e.core

theorem Batch.change (e : Batch R z P) :
    Bridge (n+1) (z.1.1.1.1.1.2+1) (owners z) (labels e.core) (owners (hopBack z))
      (bright e.seen) :=
  ⟨crossing_before e.seen e.cut e.source e.order,crossing_after e.seen e.cut e.source e.order,
   side_before e.seen e.cut e.source,side_after e.seen e.cut e.source⟩

def Batch.info (e : Batch R z P) (t i : ℕ) (q : Command F) :=
  Recorded (n+1) (z.1.1.1.1.1.2+1) (owners z) (bright e.seen) t e.splitAt i q

theorem Batch.before (e : Batch R z P) (a : i₀ < cutSize e.core) :
    e.info t i₀ (beforePart t e.core i₀) := by
  unfold cutSize core at a
  rw [(local_eq e.cut e.source).2] at a
  unfold beforePart core
  rw [(local_eq e.cut e.source).1,(local_eq e.cut e.source).2]
  exact (section_info e.change.up e.change.left (fun _ _ _ _ => rfl) a).before

theorem Batch.after (e : Batch R z P) (a : i₀ < cutSize e.core) :
    e.info t (e.splitAt+i₀) (afterPart t e.core (owners (hopBack z)) i₀) := by
  unfold cutSize core at a
  rw [(local_eq e.cut e.source).2] at a
  unfold afterPart core
  rw [(local_eq e.cut e.source).1,(local_eq e.cut e.source).2]
  exact (section_info e.change.down e.change.right (fun _ x _ y => e.change.release x y) a).after

theorem Batch.locate (e : Batch R z P) (a : i₀ < e.size) :
    e.info t i₀ (e.tape J t i₀) := by
  unfold tape
  rw [(J.agrees t z e.source e.pocket e.head).eq a]
  let b := backInput z e.source e.pocket e.head
  change i₀ < leading e.core + (stops e.core + cutSize e.core) at a
  change e.info t i₀ (stitch (requestTape t e.core) (leading e.core)
    (stitch (outwardSteps t b) (stops e.core) (afterPart t e.core (owners (hopBack z)))) i₀)
  rw [stitch];split
  · rw [requestTape,stitch];split
    · next x => exact e.before x
    exact no_record two_type
  rw [stitch];split
  · exact no_record two_type
  have x := e.after (t:=t) (i₀:=i₀-leading e.core-stops e.core) (by omega)
  rw [show e.splitAt + (i₀-leading e.core-stops e.core) = i₀ by unfold splitAt;omega] at x
  exact x

/-! The time order and the support invariant hold simultaneously for every prefix and every pair of positions in the actual tape. -/
theorem Chain.scope (c : Chain J R z P t Q l k₀ fee)
    (y : ∀ d : Look R z P, Later (n+1) g (bright d)) :
    ∀ i < l, t ≤ time (Q i) ∧ time (Q i) < t+k₀ ∧
    (Held.Online.tag (Q i) = 0 → Cone (z.1.1.1.1.1.2+1) (n+1) (owners z) g (Q i)) := by
  induction c generalizing g with
  | done => simp
  | @step _ _ _ _ _ z _ t Q l k fee e _ ih =>
    intro i v
    rw [stitch];split
    · next h =>
      have s := e.locate (J:=J) (t:=t) h
      exact ⟨s.1.symm.le,by rw [s.1];omega,fun r => (s.2 r).2.cone e.change (y e.seen)⟩
    obtain ⟨u,v,w⟩ := ih (g:=bright e.seen) (bright_more e.seen) (i-e.size) (by omega)
    exact ⟨by omega,by omega,fun r => (w r).back e.change (y e.seen)⟩

theorem Chain.compare (c : Chain J R z P t Q l k₀ fee) :
    ∀ i j, i < j → j < l → Compare (Q i) (Q j) := by
  induction c with
  | done => intro i j a b;omega
  | @step _ _ _ _ _ z _ t Q l k fee e tail ih =>
    intro i j a b
    by_cases h : j < e.size
    · rw [stitch,ite_eq_left (a.trans h),stitch,ite_eq_left h]
      exact Recorded.compare (e.locate (a.trans h)) (e.locate h) a
    rw [show stitch (e.tape J t) e.size Q j = Q (j-e.size) by rw [stitch,ite_eq_right h]]
    rw [stitch];split
    · next v =>
      have s := e.locate (J:=J) (t:=t) v
      obtain ⟨d,_,g⟩ := tail.scope (bright_more e.seen) (j-e.size) (by omega)
      have u : time (e.tape J t i) < time (Q (j-e.size)) := s.1.trans_lt d
      exact ⟨u.le,fun r y => ⟨u,(s.2 r.1).2.compare e.change (g r.2.1) r y⟩⟩
    exact ih (i-e.size) (j-e.size) (by omega) (by omega)

theorem Chain.time (c : Chain J R z P t Q l k₀ fee) (x : i₀ < l) :
    t ≤ Held.Online.time (Q i₀) ∧ Held.Online.time (Q i₀) < t+k₀ :=
  let h := c.scope (g:=fun _ => false) (by intro d i y; simp) _ x
  ⟨h.1,h.2.1⟩

/-! Validation and observable numerical effects for an arbitrary sequence of issues. Each terminal state is obtained by iterating the very same transition on the input stacks. -/
section
variable {K₀ N₀ T₀ s₀ : ℕ}

theorem Batch.valid (e : Batch R z P) (x : Positioned n z v₀) :
    Valid (e.tape J t) v₀ e.size ∧ Positioned n (hopBack z) (frames (e.tape J t) v₀ e.size) := by
  have d := position_step (t:=t) e.seen e.cut e.source e.known e.order x
  have r := J.agrees t z e.source e.pocket e.head
  refine ⟨r.valid d.1,?_⟩
  unfold tape size
  rw [r.frames le_rfl]
  exact d.2

theorem Chain.valid (c : Chain J R z P t Q l k₀ fee) (x : Positioned n z v₀) :
    Valid Q v₀ l ∧ Positioned n (hopBack^[k₀] z) (frames Q v₀ l) := by
  induction c generalizing v₀ with
  | done => exact ⟨fun _ y => False.elim (Nat.not_lt_zero _ y),x⟩
  | @step _ _ _ _ _ _ _ t _ _ _ _ e _ ih =>
    obtain ⟨u,a⟩ := e.valid (J:=J) (t:=t) x
    obtain ⟨v,y⟩ := ih a
    rw [second_frames,Function.iterate_succ_apply]
    exact ⟨u.join v,y⟩

theorem Chain.table (d : Chain J R z P t Q l k₀ fee) (y : Stacked R z P) (x : Positioned n z v₀)
    (q : Uncut A root (piles n z) (Wedge.home R) D.B C M)
    (g : Depicts z.1.1.1.1.1.2 C D.c f) :
    let out := hopBack^[k₀] z
    ∃ (U' H' : Type) (_u : Fintype U') (D' : Family F (Fin n) U') (R' : Hubs D' H')
      (P' : H' → FamilyOut F (Fin n)), ∃ C' M',
      Stacked R' out P' ∧ Uncut A root (piles n out) (Wedge.home R') D'.B C' M' ∧
      Depicts out.1.1.1.1.1.2 C' D'.c (values Q f l) := by
  induction d generalizing v₀ f C M with
  | @done U H u D R z P => exact ⟨U,H,u,D,R,P,C,M,y,q,g⟩
  | @step _ _ _ _ _ _ _ t _ _ _ _ e _ ih =>
    obtain ⟨_,_,a,⟨M',b⟩,h,_⟩ := J.correct (t:=t) e.seen q g e.cut e.source e.known e.order x
    dsimp only
    rw [Function.iterate_succ_apply,second_values]
    exact ih e.seen.next a b h

/-! Storage dimensions can be chosen once, before commands start. Dummy positions need no calls and enlarge the board by only a constant factor. -/
section
open Alarm.Pilot (fetch message)
variable {δ : ℝ}

section

structure Padding (m n K N s : ℕ) : Prop where
  sub : m ≤ n
  rows : 20*(m+1) ≤ K
  cols : n+1 ≤ N
  fit : K ≤ N
  live : 0 < s
  side : s*s ≤ K

namespace Padding

theorem twenty (a : m ≤ n) (h : 0 < s₀) (x : s₀*s₀ ≤ 20*(m+1)) :
    Padding m n (20*(m+1)) (20*(n+1)) s₀ :=
  ⟨a,le_rfl,by omega,Nat.mul_le_mul_left _ (Nat.succ_le_succ a),h,x⟩

theorem room (a : Padding m n K₀ N₀ s₀) : Windows.Pending.Room K₀ N₀ s₀ :=
  ⟨a.live,a.side,a.side.trans a.fit⟩

theorem start (a : Padding z.1.1.1.1.1.2 n K₀ N₀ s₀) :
    Positioned n z (Held.Online.init K₀ N₀ f) :=
  Holds.init (Nat.succ_pos _) (Nat.succ_le_succ a.sub) (by have := a.rows;omega) a.cols

end Padding

namespace Chain

variable (d₀ : Chain J R z P t Q l k₀ fee)
  (a₁ : Padding z.1.1.1.1.1.2 n K₀ N₀ s₀)
include d₀ a₁

theorem sizes : l ≤ 8*(t+k₀)*N₀ ∧ localCount Q l true ≤ 2*K₀ ∧
    localCount Q l false ≤ 2*N₀ ∧ bulks Q l ≤ K₀ := by
  obtain ⟨y,r⟩ := d₀.transfers
  have m := a₁.rows
  have u := a₁.cols
  refine ⟨?_,(r true).trans (Nat.mul_le_mul_left _ (show z.1.1.1.1.1.2+1 ≤ K₀ by omega)),
    (r false).trans (Nat.mul_le_mul_left _ u),y.trans m⟩
  rw [d₀.duration.2]
  apply le_trans (b:= (t+k₀)*(8*N₀))
  · exact Nat.mul_le_mul (Nat.le_add_left _ _) (by have := a₁.sub;omega)
  exact le_of_eq (by ring)

end Chain

end

/-! At the midpoint of each batch the explicit table represents all and only the numerical data required for the deadline test. The issued tape is split by index, including its time-zero commands. -/
def half (m n : ℕ) := m+1+3*(n+1)
def widthAt (m n i : ℕ) := i*(2*half m n)
def midpoint (m n i : ℕ) := widthAt m n i + half m n

theorem width_succ : widthAt m n (i₀+1) = widthAt m n i₀ + 2*half m n := Nat.succ_mul _ _

theorem edge (h : i₀ < k₀) : midpoint m n i₀ < widthAt m n k₀ := by
  have g := Nat.mul_le_mul_right (2*half m n) (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at g
  unfold midpoint widthAt
  have : 0 < half m n := by unfold half;omega
  omega

theorem middle_succ : midpoint m n (i₀+1) = 2*half m n + midpoint m n i₀ := by
  rw [midpoint,width_succ,midpoint];omega

theorem Batch.headSize (e : Batch R z P) :
    leading e.core = half z.1.1.1.1.1.2 n := by
  unfold leading cutSize core half
  rw [stops_eq e.cut,(local_eq e.cut e.source).2]
  omega

theorem Chain.active (d : Chain J R z P t Q l k₀ fee) :
    ∀ i < k₀, 0 < leftTime (hopBack^[i] z) := by
  induction d with
  | done => intro i x;omega
  | step e _ ih =>
    rintro (_|i) x
    · exact e.seen.pos.trans_le e.seen.le
    rw [Function.iterate_succ_apply]
    exact ih i (by omega)

theorem Chain.between (d : Chain J R z P t Q l k₀ fee) (x : Positioned n z v₀)
    (q : Uncut A root (piles n z) (Wedge.home R) D.B C M)
    (g : Depicts z.1.1.1.1.1.2 C D.c f) :
    ∀ i < k₀, Alarm.Between (armed (hopBack^[i] z)) (values Q f (midpoint z.1.1.1.1.1.2 n i)) := by
  induction d generalizing v₀ f C M with
  | done => intro i h;omega
  | @step _ _ _ _ _ z _ t _ _ _ _ e _ ih =>
    obtain ⟨_,b,a,⟨M',c⟩,h,_⟩ := J.correct (t:=t) e.seen q g e.cut e.source e.known e.order x
    rintro (_|i) y
    · have k : midpoint z.1.1.1.1.1.2 n 0 = leading e.core := by simp [midpoint,widthAt,e.headSize]
      have r : leading e.core ≤ e.size := Nat.le_add_right _ _
      rw [k,first_values r]
      exact b
    rw [Function.iterate_succ_apply,middle_succ,
      show 2*half z.1.1.1.1.1.2 n = e.size from e.length.symm,second_values]
    exact ih a c h i (by omega)

end

end

end Uncut

end NR53.Phys
