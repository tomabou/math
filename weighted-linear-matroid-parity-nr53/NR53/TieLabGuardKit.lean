import NR53.TieLabGuardCostLevel
import NR53.TieLabGuardCertificate
import NR53.TieLabGuardFee

/-! Numerical observations needed to state the price of one iteration. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer.Guard
open Finset Snapshot Phase Packing Substitute.Pool Ordinary
open NR53.Interval NR53.Interval.Restarting
open Recovery.Extract Renew Restitch Repair.Actual
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {k : ℕ} {δ : ℝ} {d : Reader F} {r p h u t : ℕ}
  {a : Settings} {s y : State F}
  {A : Mat F a.1.1 a.1.2} {w : Fin a.1.2 → ℤ} {L : Prices a.1.1 h}
  {c : Fin a.1.2 → ℤ} {n N j : ℕ} {issuer : Phys.Uncut.Issuer F}
  {solver : Sparse.Input F → Sparse.Stage F}
  {b f : NR53.Counts} {z : Slim.Start F}

section

structure Point (F : Type) [Field F] [DecidableEq F] where
  a : Settings
  x : Cell F
  N : ℕ
  h : ℕ
  A : Mat F a.1.1 a.1.2
  c : Fin a.1.2 → ℤ
  L : Prices a.1.1 h
  ok : Model a A c L N x
  range : Side a
  size : 165 ≤ N

variable (y₀ : Point F)

def Point.incoming := port y₀.a y₀.x
def Point.active := y₀.x.1
def Point.needs := interrupted y₀.a y₀.x
def Point.live := awake y₀.a y₀.x
def Point.moved (d : Reader F) := removes d y₀.a y₀.x
def Point.query := Rescan.query (head y₀.a y₀.x) (state y₀.x)
def Point.file (d : Reader F) := book d (head y₀.a y₀.x) (state y₀.x)
def Point.data := (head y₀.a y₀.x,state y₀.x)
def Point.response (d : Reader F) := (d y₀.query).2
def Point.lag := logFactor y₀.N
def Point.next (d : Reader F) (solver : Sparse.Input F → Sparse.Stage F) :=
  step d solver y₀.a y₀.x
def Point.out (d : Reader F) (solver : Sparse.Input F → Sparse.Stage F) :=
  port y₀.a (y₀.next d solver)
def Point.cost (d : Reader F) (solver : Sparse.Input F → Sparse.Stage F) :=
  units y₀.a y₀.x (y₀.next d solver)
def Point.time (δ : ℝ) (E : ℕ) (d : Reader F) (solver : Sparse.Input F → Sparse.Stage F) :=
  bill δ y₀.a.2.1.1 y₀.N E (y₀.cost d solver)

theorem Point.enough (p : 0 < δ) (w : y₀.active = true) (E : ℕ) :
    (y₀.N:ℝ) ≤ y₀.time δ E d solver :=
  (enough_N y₀.ok.view.positive p.le (enough_units (a:=y₀.a) (x:=y₀.x) (y₀:=y₀.next d solver) y₀.ok.view.positive w)).trans at_least

theorem Point.room : y₀.a.1.1 ≤ y₀.N ∧ y₀.a.1.2 ≤ y₀.N := by
  have t : y₀.a.1.2+y₀.a.1.1+width (state y₀.x)+1 ≤ y₀.N := y₀.ok.view.room.main
  omega

end

/-! Control tests use only visible data. -/
section
variable (v : I → Point F) {T : I → ℝ} {Q : I → ℕ}

theorem pay_watch (b : Budget T) (m : ∀ i, ((v i).N:ℝ) ≤ T i) :
    Paid F (fun i => (v i).incoming) (fun i => (v i).needs) T := by
  have h := Paid.input (F:=F) (a:=fun i => (v i).incoming) (T:=T)
  have f := h.snd.fst.thenFixed Feed.fixed_bare b
  let z := fun i => Feed.bare (v i).incoming.2.1
  exact f.seq (pay_observe (a:=fun i => (z i).1) b
    (fun i => (Nat.cast_le.mpr (v i).room.2).trans (m i)) (fun i => (z i).2))

theorem pay_cardinal (b : Budget T) (m : ∀ i, ((v i).N:ℝ) ≤ T i) :
    Paid F (fun i => (v i).incoming) (fun i => (remain (v i).a (v i).x).card) T := by
  have h := (Paid.input (F:=F) (a:=fun i => (v i).incoming) (T:=T)).snd.fst
  exact (h.fst.fst.fst.pair h.snd.fst.snd).seq
    (pay_card (fun i => (v i).a.1.1) (fun i => (state (v i).x).1.2)
      b (fun i => (Nat.cast_le.mpr (v i).room.1).trans (m i)))

theorem pay_active (b : Budget T) (m : ∀ i, ((v i).N:ℝ) ≤ T i) :
    Paid F (fun i => (v i).incoming) (fun i => (v i).live) T :=
  (pay_cardinal v b m).thenFixed ((Fixed.num 0).lt Fixed.var) b

/-! The same packed command is reconstructed from a surface and a sparse directory. -/
theorem fixed_plain (b : Budget T) :
    Paid F (fun i => (v i).incoming) (fun i => (Window.plain (v i).query,(v i).x.2.2)) T := by
  have t := (Paid.input (F:=F) (a:=fun i => (v i).incoming) (T:=T)).snd
  have g := t.fst.thenFixed (Feed.fixed_bare.seq fixed_query) b
  exact (g.fst.fst.pair g.snd).pair t.snd

theorem pay_moved (b : Budget T) (m : ∀ i, ((v i).N:ℝ) ≤ T i)
    (g : Paced F (fun i => (v i).incoming) (fun i => (v i).response d) T Q) :
    Paced F (fun i => (v i).incoming) (fun i => (v i).moved d) T Q := by
  have u := Paced.input (F:=F) (a:=fun i => (v i).incoming) (T:=T) (Q:=Q)
  have y := (u.snd.fst.fst.fst.fst.pair g.snd).thenPaid
    (pay_card (fun i => (v i).a.1.1) (fun i => ((v i).response d).2)
      b (fun i => (Nat.cast_le.mpr (v i).room.1).trans (m i)))
  exact (y.pair ((pay_cardinal v b m).paced Q)).thenFixed (Fixed.var.fst.lt Fixed.var.snd) b

end

/-! Use a common decoder and a single R.3 program for all positions. -/
section
open Phys.Uncut Phys.Uncut.Timeline.Track

structure Kit (F : Type) [Field F] [DecidableEq F] (δ : ℝ) where
  k : ℕ
  E : ℕ
  d : Reader F
  issuer : Issuer F
  solver : Sparse.Input F → Sparse.Stage F
  service : Wide.Service issuer δ (Wide.price δ E) logFactor
  prepared : Window.Prepared k δ d
  supply : Forest.Solves solver
  big : 32 ≤ k
  pos : 0 < δ
  small : δ ≤ 1/2

theorem kit (p : 0 < δ) (q : δ ≤ 1/2) (E : ℕ)
    (v : Wide.Service issuer δ (Wide.price δ E) logFactor) :
    ∃ z : Kit F δ, z.E = E ∧ z.issuer = issuer ∧ z.k = 32 := by
  obtain ⟨d,g⟩ := Window.prepared F (by decide : 0 < 32) p
  obtain ⟨s,h⟩ := Forest.solver_exists v p q
  exact ⟨⟨32,E,d,issuer,s,v,g,h,le_rfl,p,q⟩,rfl,rfl,rfl⟩

variable (e : Kit F δ) (y₀ : Point F)

theorem Kit.decode : Decoder e.k δ e.d := ⟨e.prepared.valid,e.prepared.paid⟩

def Kit.read := y₀.response e.d
def Kit.update := y₀.out e.d e.solver
def Kit.file := y₀.file e.d
def Kit.tick := y₀.time δ e.E e.d e.solver
def Kit.localTime := basic δ y₀.a.2.1.1 y₀.N (y₀.cost e.d e.solver)

theorem Kit.budget : 1 ≤ e.tick y₀ := one

theorem Kit.room (h : y₀.active = true) : (y₀.N:ℝ) ≤ e.tick y₀ := y₀.enough e.pos h _

theorem Kit.units_min (h : y₀.active = true) : y₀.a.2.1.1^15 ≤ y₀.cost e.d e.solver :=
  enough_units y₀.ok.view.positive h

end

end NR53.Branched.Rescan.Outer.Guard
