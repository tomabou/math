import NR53.UncutMiddle
import NR53.RelayConforms
import NR53.MassMeterFlow
import NR53.RelayLength
import NR53.PilotRectangle

/-! Canonical clock history of an arbitrary initial cabinet, indexed by actual stops. The history is used to prove bounds and is not part of the program input. -/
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
variable {K₀ N₀ T₀ s₀ : ℕ}
open Alarm.Pilot (fetch message)
variable {δ : ℝ}
namespace Timeline
open Alarm
variable {p₁ : Alarm.Relay.Scan F} {c₀ : ℕ}

def initial (z : Cabinet F) := Relay.starter (armed z)
def dial (z : Cabinet F) := (boot (initial z)).1
def period (z : Cabinet F) := Relay.period (dial z)
def count (z : Cabinet F) (k : ℕ) := period z * k
def phase (z : Cabinet F) (i : ℕ) := i / period z
def stageAt (z : Cabinet F) (k : ℕ) := armed (hopBack^[k] z)
def heldAt (z : Cabinet F) (k : ℕ) :=
  if k = 0 then Relay.clear else (Relay.blockOf (stageAt z (k-1))).1
def signals (z : Cabinet F) (i : ℕ) :=
  Relay.change (dial z) (i % period z) (heldAt z (phase z i)) (stageAt z (phase z i))
def reference (z : Cabinet F) (i : ℕ) := stageAt z (phase z i)
def raw (n : ℕ) (z : Cabinet F) (Q : Tape F) (f : Grid F) (i : ℕ) :=
  values Q f (midpoint z.1.1.1.1.1.2 n (phase z i))

theorem period_pos : 0 < period z := Nat.succ_pos _

theorem size : Alarm.shape (dial z) (armed z) := ⟨rfl,rfl⟩

theorem count_succ : count z (k₀+1) = count z k₀ + period z := Nat.mul_succ _ _

theorem phase_lt (h : i₀ < count z k₀) : phase z i₀ < k₀ := Nat.div_lt_of_lt_mul h

theorem phase_eq (h : i₀ < period z) : phase z (count z k₀ + i₀) = k₀ := by
  rw [phase,count,Nat.mul_add_div period_pos,Nat.div_eq_of_lt h,Nat.add_zero]

theorem at_tick (h : i₀ < period z) :
    signals z (count z k₀ + i₀) =
      Relay.change (dial z) i₀ (heldAt z k₀) (stageAt z k₀) ∧
    reference z (count z k₀ + i₀) = stageAt z k₀ := by
  rw [signals,reference,phase_eq h,count,Nat.mul_add_mod,Nat.mod_eq_of_lt h]
  exact ⟨rfl,rfl⟩

theorem copies : Relay.Copies (dial z) (signals z) (reference z) (count z k₀)
    (heldAt z k₀) (stageAt z k₀) := fun _ e => at_tick e

def pulse (z : Cabinet F) (k : ℕ) := count z k + (Alarm.rows (dial z)+Alarm.cols (dial z))

theorem pulse_next : pulse z k₀ + 1 = count z (k₀+1) := by
  rw [count_succ,pulse,add_assoc]
  rfl

theorem at_pulse :
    signals z (pulse z k₀) = Relay.launch (stageAt z k₀) ∧
    reference z (pulse z k₀) = stageAt z k₀ := by
  have e := at_tick (z:=z) (k₀:=k₀)
    (i₀:=Alarm.rows (dial z)+Alarm.cols (dial z)) (Nat.lt_succ_self _)
  rw [Relay.change_end] at e
  exact e

theorem pulse_phase : phase z (pulse z k₀) = k₀ := phase_eq (Nat.lt_succ_self _)

theorem pulse_lt (h : i₀ < k₀) : pulse z i₀ < count z k₀ := by
  change pulse z i₀ + 1 ≤ count z k₀
  rw [pulse_next]
  exact Nat.mul_le_mul_left _ h

/-! The row request of the clock is always inside the unpadded rectangle. Extra storage on either axis cannot change the answer to a test. -/
section
variable {u₁ : Alarm.Plan} {a₂ : Front.Drive F} {x₁ : Alarm.Relay.Order} {h₁ : Alarm.Relay.Status}

theorem dims (z : Cabinet F) (i : ℕ) :
    (hopBack^[i] z).1.1.1.1.1 = z.1.1.1.1.1 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply'];exact ih

theorem stage_shape : Alarm.shape (dial z) (stageAt z k₀) := by
  have y := dims z k₀
  exact ⟨congrArg (fun w => w.2+1) y.symm,congrArg Prod.fst y.symm⟩

theorem signal_route (h : Relay.tag (signals z i₀) = 2) :
    Relay.routes (signals z i₀) = routeOf (reference z i₀) := by
  have x : i₀ % period z < period z := Nat.mod_lt _ period_pos
  have u := Nat.le_of_lt_succ (show i₀ % period z <
    (Alarm.rows (dial z)+Alarm.cols (dial z)).succ from x)
  rcases u.eq_or_lt with y|y
  · rw [signals,y,Relay.change_end];rfl
  exact ((Relay.change_toward (a:=stageAt z (phase z i₀)) stage_shape (heldAt z (phase z i₀)) y).1 h).elim

theorem first_row (u : Alarm.shape u₁ a₂) (h : i₀ < Alarm.rows u₁) :
    (routeOf a₂).1 i₀ < Alarm.rows u₁ := by
  rw [u.1] at h ⊢
  simp only [routeOf,mapped,tab_in _ _ h]
  split <;> omega

theorem padded (u : Alarm.shape u₁ a₂) (e : Relay.routes x₁ = routeOf a₂)
    (s : Held.Stored v₀ b₀) (p : Picture v₀ f)
    (r : Alarm.rows u₁ ≤ v₀.1.1) (c : n ≤ v₀.1.2)
    (x : WithinBoard u₁ (Relay.routes x₁) n)
    (y : Alarm.Agrees u₁ a₂ (routed (Relay.routes x₁) (Held.signed (Alarm.rows u₁) f))) :
    Relay.Ready u₁ a₂ (Relay.routes x₁) v₀ b₀ := by
  have v : WithinBoard u₁ (Relay.routes x₁) v₀.1.2 :=
    ⟨fun j l => (x.1 _ l).trans_le c,fun j l => (x.2 _ l).trans_le c⟩
  refine ⟨s,v,?_⟩
  intro j l i d
  have q : (Relay.routes x₁).1 j < Alarm.rows u₁ := by rw [e];exact first_row u l
  refine Iff.trans ?_ (y j l i d)
  simp only [routed,p.alternate (v.1 _ l) (v.2 _ d),Held.signed,
    decide_eq_true q,decide_eq_true (q.trans_le r),↓reduceIte]

theorem allowed (a : Pilot.Test u₁ h₁ x₁ a₂ n (Held.signed (Alarm.rows u₁) f))
    (e : Relay.tag x₁ = 2 → Relay.routes x₁ = routeOf a₂)
    (s : Held.Stored v₀ b₀) (p : Picture v₀ f)
    (r : Alarm.rows u₁ ≤ v₀.1.1) (c : n ≤ v₀.1.2) :
    Relay.Allowed u₁ h₁ x₁ v₀ b₀ a₂ := by
  unfold Pilot.Test at a
  unfold Relay.Allowed Relay.Legal
  split_ifs at a ⊢
  · exact a
  · exact a
  · next h =>
    obtain ⟨m,l,t,b,z,k,f,x,y⟩ := a
    exact ⟨m,l,t,b,z,k,f,padded m (e h) s p r c x y⟩
  exact a

end

/-! The instantaneous values in the two programs induce a complete clock script, including the final boundary. -/
theorem make_script
    (a : ∀ i < k₀, 0 < leftTime (hopBack^[i] z))
    (v : ∀ i < k₀, Alarm.Between (stageAt z i) (values Q f (midpoint z.1.1.1.1.1.2 n i))) :
    Relay.Script (dial z) (signals z) (reference z) (raw n z Q f) z Relay.clear 0 (count z k₀) k₀ := by
  have more (d i : ℕ) (l : i+d = k₀) :
      Relay.Script (dial z) (signals z) (reference z) (raw n z Q f)
        (hopBack^[i] z) (heldAt z i) (count z i) (count z k₀) d := by
    induction d generalizing i with
    | zero =>
      rw [Nat.add_zero] at l
      subst i
      exact .done le_rfl (fun _ x y => (Nat.not_lt_of_ge x y).elim)
    | succ d ih =>
      have u : i < k₀ := by omega
      have b : count z i + Relay.period (dial z) ≤ count z k₀ := by
        rw [← show count z (i+1) = count z i + Relay.period (dial z) from count_succ]
        exact Nat.mul_le_mul_left _ u
      refine .more (a i u) le_rfl b (fun _ x y => (Nat.not_lt_of_ge x y).elim) copies ?_ ?_
      · change Alarm.Between (stageAt z i) (raw n z Q f (pulse z i))
        rw [raw,pulse_phase]
        exact v i u
      have g := ih (i+1) (by omega)
      rw [Function.iterate_succ_apply',count_succ,
        show heldAt z (i+1) = (Relay.blockOf (stageAt z i)).1 by simp [heldAt]] at g
      exact g
  simpa only [Function.iterate_zero_apply,count,mul_zero,heldAt,↓reduceIte] using more k₀ 0 (zero_add _)

theorem clock_script (d : Chain J R z P t Q l k₀ fee) (x : Positioned n z v₀)
    (q : Uncut A root (piles n z) (Wedge.home R) D.B C M)
    (g : Depicts z.1.1.1.1.1.2 C D.c f) :
    Relay.Script (dial z) (signals z) (reference z) (raw n z Q f) z Relay.clear 0 (count z k₀) k₀ :=
  make_script d.active (d.between x q g)

/-! A common trace object for the board and the clock. It contains only mathematical projections. In particular neither trace is supplied to the online program. -/
section

structure Track (F : Type) where
  start : Cabinet F
  wide : ℕ
  high : ℕ
  cols : ℕ
  window : ℕ
  stops : ℕ
  tape : Tape F
  grid : Grid F
  ranking : Mem ℕ

namespace Track
variable (a₃ : Track F)

def top := a₃.start.1.1.1.1.1.2
def pos (i : ℕ) := widthAt a₃.top a₃.wide i
def middle (i : ℕ) := midpoint a₃.top a₃.wide i
def history := replay a₃.high a₃.cols a₃.window (a₃.pos a₃.stops) (metered a₃.tape) a₃.grid
def panel := Held.Online.live (fetch F) a₃.history
def frame (i : ℕ) := a₃.panel (a₃.pos i)
def during (i : ℕ) := a₃.panel (a₃.middle i)
def snapshots (i : ℕ) := a₃.during (phase a₃.start i)
def calls := count a₃.start a₃.stops
def capacity := 2*a₃.window
def journal (p : Relay.Scan F) :=
  Relay.record p (initial a₃.start) (signals a₃.start) a₃.snapshots
def row (p : Relay.Scan F) (i : ℕ) := a₃.journal p (count a₃.start i)
def report (p : Relay.Scan F) (i : ℕ) := (a₃.row p (i+1)).2.2.2

structure Sound (a : Track F) : Prop where
  fit : Padding a.top a.wide a.high a.cols a.window
  base : ∃ (U H : Type) (_ : Fintype U) (D : Family F (Fin a.wide) U) (R : Hubs D H)
    (P : H → FamilyOut F (Fin a.wide)), Stacked R a.start P
  order : Ordered a.wide a.start
  valid : LegalRun (fetch F) a.history 1
  price : ∀ δ : ℝ, 0 ≤ δ → Held.Online.plan δ (fetch F) a.history 1 ≤
    meterFee δ a.high a.cols a.window a.stops
  script : Relay.Script (dial a.start) (signals a.start) (reference a.start)
    (raw a.wide a.start a.tape a.grid) a.start Relay.clear 0 a.calls a.stops

end Track

def track (z : Cabinet F) (n K N s k : ℕ) (Q : Tape F) (f : Grid F) (ρ : Mem ℕ) : Track F :=
  ⟨z,n,K,N,s,k,Q,f,ρ⟩

theorem sound {ρ : Mem ℕ} (d : Chain J R z P 0 Q l k₀ fee)
    (x : Padding z.1.1.1.1.1.2 n K₀ N₀ s₀) (y : Stacked R z P) (o : Ordered n z)
    (q : Uncut A root (piles n z) (Wedge.home R) D.B C M)
    (g : Depicts z.1.1.1.1.1.2 C D.c f) :
    (track z n K₀ N₀ s₀ k₀ Q f ρ).Sound := by
  have e : l = widthAt z.1.1.1.1.1.2 n k₀ := d.duration.2
  subst l
  obtain ⟨u,w,b,r₁⟩ := d.sizes x
  refine ⟨x,⟨U,H,inferInstance,D,R,P,y⟩,o,
    metered_run d.compare x.room (d.valid (x.start (f:=f))).1 r₁ x.fit,?_,
    clock_script d (x.start (f:=f)) q g⟩
  intro δ h
  have v := metered_plan (B:=f) h x.room x.fit u w b r₁ (fun _ a => (d.time a).2.le)
  rw [zero_add] at v
  exact v

end

/-! Clock inputs at every actual substep come from the matching pending frame of the numerical stream. No equality of independent oracle replies is required. -/
namespace Track
variable {a₃ : Track F}

theorem cut_le (h : i₀ ≤ a₃.stops) : a₃.pos i₀ ≤ a₃.pos a₃.stops :=
  Nat.mul_le_mul_right _ h

theorem pulse_view (a : Track F) (i : ℕ) : a.snapshots (pulse a.start i) = a.during i := by
  rw [snapshots,pulse_phase]

namespace Sound
variable (d₃ : a₃.Sound)
include d₃

theorem axes : a₃.start.1.1.1.1.1.1 = a₃.wide := by
  obtain ⟨U,H,v,D,R,P,y⟩ := d₃.base
  exact y.root.data.length

theorem inside (h : i₀ < a₃.calls) :
    Held.Stored (a₃.snapshots i₀) a₃.capacity ∧
    Picture (a₃.snapshots i₀) (raw a₃.wide a₃.start a₃.tape a₃.grid i₀) := by
  have u : a₃.middle (phase a₃.start i₀) < a₃.pos a₃.stops := edge (phase_lt h)
  have e := (d₃.valid.preserve u.le).2
  rw [fetch_values] at e
  simp only [history,Mass.replay,metered_values] at e
  exact ⟨d₃.valid.stored u.le,e⟩

theorem clocks : Relay.Valid (initial a₃.start) (signals a₃.start) a₃.snapshots
    (reference a₃.start) a₃.capacity a₃.calls := by
  obtain ⟨U,H,v,D,R,P,y⟩ := d₃.base
  have c := Relay.Script.checked (b₀:=initial a₃.start) d₃.script rfl rfl y
  intro i h
  obtain ⟨p,w⟩ := d₃.inside h
  apply allowed (c i (Nat.zero_le _) h) signal_route p w
  · change a₃.top+1 ≤ (a₃.snapshots i).1.1
    have s : (a₃.snapshots i).1.1 = a₃.high := congrArg Prod.fst live_dim
    rw [s];have := d₃.fit.rows;omega
  have s : (a₃.snapshots i).1.2 = a₃.cols := congrArg Prod.snd live_dim
  rw [s];exact d₃.fit.cols

theorem geometry : Pilot.Rectangle (initial a₃.start) a₃.high a₃.cols := by
  have y := d₃.fit.rows
  refine ⟨by omega,d₃.fit.fit,show a₃.top+1 ≤ a₃.high+1 by omega,?_⟩
  exact d₃.axes.trans_le ((Nat.le_succ _).trans d₃.fit.cols)

theorem result (e : Relay.Performs p₁ c₀) (l : i₀ < a₃.stops) :
    (a₃.row p₁ (i₀+1)).2.1 = elapsed (hopBack^[i₀] a₃.start) ∧
    Alarm.distinct (a₃.report p₁ i₀) ∧
    Front.Look.Output (dial a₃.start) (hopBack^[i₀] a₃.start) (a₃.report p₁ i₀) := by
  have u := d₃.clocks.reply e (pulse_lt l)
    (show Relay.tag (signals a₃.start (pulse a₃.start i₀)) = 2 by rw [at_pulse.1];rfl)
  rw [pulse_next,at_pulse.2] at u
  exact ⟨u.1,u.2.1,stage_shape,u.2.2⟩

end Sound

end Track

end Timeline
end Uncut

end NR53.Phys
