import NR53.HIStay
import NR53.HitCost

/-! A concrete interface to the two cell updates. The scheduler reads
the same slot arrays the update code writes. The exit uses exactly the
two retained paths from the successful comparison. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.HI
section
open Finset UMP.HI UMP.HI.Reverse UMP.HI.Config UMP.Dictionary
variable {r p N j k : ℕ} {J : Selection p} {S : Selection r}
  {F : Type} [Field F] [DecidableEq F] {M : Three.Data J S F}
open Cursor

section
variable {Z : Type}

abbrev Arena (F : Type) (p r N : ℕ) := UMP.HI.State (Vertex p r (N+1)) F
abbrev ExtraData (Z : Type) := Strand × Strand × Z
abbrev Desk (Z : Type) := Buffer (ExtraData Z)

def buckets (v : VL (Vertex p r N)) : Mem Ids :=
  fun i => Tape.raw ident (v.bucket i)

def showResult (y : Desk Z) : Notice := (y.1,y.2.2.1,y.2.2.2.1)

def announced (J : Selection p) (S : Selection r) :
    Result (Arena F p r N) (Vertex p r (N+1)) → Notice
  | .done _ => failed
  | .hit t j u v => (2*j+1,stored J S (t.path u),stored J S (t.path v))

structure View (F Z : Type) (J : Selection p) (S : Selection r) (N : ℕ) where
  records : Arena F p r N → Z → Prop
  account : Arena F p r N → ℕ
  rate : ℕ
  pos : 1 ≤ rate

namespace View
variable (d : View F Z J S N)

def task : Task (Arena F p r N) (Vertex p r (N+1)) (Desk Z) where
  current t y := showResult y = failed ∧ y.2.1 = buckets t.vl ∧ d.records t y.2.2.2.2
  found t k u v y := showResult y = announced J S (.hit t k u v) ∧ d.records t y.2.2.2.2
  sizes t := t.vl.size
  account := d.account
  rate := d.rate
  pos := d.pos

omit [Field F] [DecidableEq F] in
theorem visible : Visible d.task where
  zero := fun _ _ q => congrArg Prod.fst q.1
  pos := by
    intro t k i j y e
    have h : showResult y = announced J S (.hit t k i j) := e.1
    have u : y.1 = 2*k+1 := congrArg Prod.fst h
    rw [u]; omega
  size := by
    intro t y q i
    rw [q.2.1];rfl

omit [Field F] [DecidableEq F] in
theorem faithful {z : Result (Arena F p r N) (Vertex p r (N+1))} {y : Desk Z}
    (h : d.task.Represents z y) : showResult y = announced J S z := by
  cases z with
  | done => exact h.1
  | hit => exact h.1

omit [Field F] [DecidableEq F] in
theorem state {z : Result (Arena F p r N) (Vertex p r (N+1))} {y : Desk Z}
    (h : d.task.Represents z y) : d.records z.state y.2.2.2.2 := by
  cases z with
  | done => exact h.2.2
  | hit => exact h.2

theorem controls_base (M : Three.Data J S F) (cap : 2*p ≤ N) (sz : 2*J.card+S.card = r) :
    Cursor.Valid d.task (cfg J S N).model (workset M N) r :=
  ⟨d.visible,(stay M cap).paths.updates.law,fun _ _ _ h => VL.vacant h,
    fun _ _ i j ok h l => ordering M cap sz ok i j h l⟩

end View

theorem notice_eq (x : NR53.Ordinary.State F) (k : ℕ) :
    notify x k = announced (x.1.decode x.2.1) (singles x)
      (full (initial x) (2*x.1.pairs+x.1.rows) k) := by
  unfold notify pass
  rw [equal_schedule _ (Nat.le_add_right _ _)]
  cases full (initial x) (2*x.1.pairs+x.1.rows) k <;> rfl

end

/-! Running the live scheduler, with a scalar input header. The
remaining work account is evaluated on the actual final state. -/
section
variable {Z : Type} {b : Cells F (ExtraData Z)} {d : View F Z J S N}

def dims (p r k : ℕ) : Header := (2*p+r+2*(2*p+r+1),2*p,r,k)

theorem dims_fixed : Fixed F (fun a : (ℕ × ℕ) × ℕ => dims a.1.2 a.1.1 a.2) := by
  have v := Fixed.var (F := F) (X := (ℕ × ℕ) × ℕ)
  have g := (Fixed.num 2).times v.fst.snd
  have f := g.inc v.fst.fst
  exact (f.inc ((Fixed.num 2).times (f.inc (.num 1)))).pair
    (g.pair (v.fst.fst.pair v.snd))

theorem header_eq (J : Selection p) (S : Selection r) (k : ℕ) :
    header ((cfg J S (2*p+r)).model (F := F)) r k = dims p r k := by
  have w : (cfg J S (2*p+r)).input.length = 2*p := input_size
  apply Prod.ext
  · change Fintype.card (Vertex p r (2*p+r+1)) = _
    simp [dims,Vertex]; ring
  · exact congrArg (fun i => (i,r,k)) w

theorem playing {d : View F Z J S (2*p+r)}
    (run : Controls b d.task (cfg J S (2*p+r)).model (workset M (2*p+r)) r k)
    (sz : 2*J.card+S.card = r) (hr : 0 < r) (hk : k ≤ r)
    (y : Desk Z) (h : d.task.current ((cfg J S (2*p+r)).start (fill M (2*p+r+1))) y) :
    let z := full M (2*p+r) k
    let t := b.play.code.run (dims p r k,y)
    showResult t.1 = announced J S z ∧ t.2 ≤ b.play.factor *
      (d.rate * (9*r*(r+2*p)) + d.account z.state) := by
  have cap := Nat.le_add_right (2*p) r
  have q := run.play (ready M cap) y h
  rw [header_eq] at q
  obtain ⟨rep,_,bill⟩ := q
  refine ⟨d.faithful rep,bill.trans (Nat.mul_le_mul_left _ ?_)⟩
  have eq : ((cfg J S (2*p+r)).model (F := F)).inputs = 2*p := input_size
  rw [Task.cost,eq]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (scan_budget M cap k sz hr hk))
    (Nat.sub_le _ _)

end

end

/-! Join the scheduler and the exit scan at the actual ordinary chart.
Neither a schedule nor the identity of a hit occurs in the raw input. -/
section
open Cursor Route
variable {F Z : Type} [Field F] [DecidableEq F] {b : Cells F (ExtraData Z)}
  {x : Ordinary.State F} {I : Type*} {T : I → ℝ}

abbrev Display (Z : Type) (x : Ordinary.State F) :=
  View F Z (x.1.decode x.2.1) (singles x) (2*x.1.pairs+x.1.rows)

def opened (x : Ordinary.State F) :=
  (cfg (x.1.decode x.2.1) (singles x) (2*x.1.pairs+x.1.rows)).start
    (UMP.HI.Reverse.fill (initial x) (2*x.1.pairs+x.1.rows+1))

def drives (b : Cells F (ExtraData Z)) (x : Ordinary.State F) (d : Display Z x) :=
  Controls b d.task (cfg (x.1.decode x.2.1) (singles x) (2*x.1.pairs+x.1.rows)).model
    (workset (initial x) (2*x.1.pairs+x.1.rows)) x.1.rows (x.1.rows/2)

def total (x : Ordinary.State F) (d : Display Z x) :=
  d.rate*(9*x.1.rows*(x.1.rows+2*x.1.pairs)) +
  d.account (full (initial x) (2*x.1.pairs+x.1.rows) (x.1.rows/2)).state

theorem from_cells (x : I → Ordinary.State F) (d : ∀ i, Display Z (x i)) (y : I → Desk Z)
    (ok : ∀ i, Valid (x i)) (pos : ∀ i, 0 < (x i).1.rows)
    (drive : ∀ i, drives b (x i) (d i))
    (initially : ∀ i, (d i).task.current (opened (x i)) (y i))
    (ht : Budget T) (r : ∀ i, ((x i).1.rows:ℝ) ≤ T i)
    (p : ∀ i, ((x i).1.pairs:ℝ) ≤ T i)
    (load : Paid F (fun i => Route.entry (x i)) y T)
    (C : ℕ) (bound : ∀ i, (total (x i) (d i) : ℝ) ≤ C*T i) :
    Paid F (fun i => Route.entry (x i)) (fun i => (first F).run (x i)) T := by
  have u := Paid.input (F := F) (T := T) (a := fun i => Route.entry (x i))
  have v := Fixed.var (F := F) (X := ℕ × ℕ)
  have m := u.fst.fst.fst.thenFixed ((v.pair (v.fst.quot (.num 2))).seq dims_fixed) ht
  have out : Paid F (fun i => Route.entry (x i)) (fun i => notify (x i) ((x i).1.rows/2)) T := by
    apply (m.pair load).seq
    have raw := Fixed.var (F := F) (X := Desk Z)
    have f : Fixed F (showResult (Z := Z)) :=
      raw.fst.pair (raw.snd.snd.fst.pair raw.snd.snd.snd.fst)
    let a := fun i => (dims (x i).1.pairs (x i).1.rows ((x i).1.rows/2),y i)
    have w : Paid F a (fun i => (b.play.code.run (a i)).1) T := by
      refine ⟨b.play.code,b.play.factor*C,fun i => ⟨rfl,?_⟩⟩
      have q := playing (drive i) (ok i).2 (pos i) (Nat.div_le_self _ _) _ (initially i)
      rw [Nat.cast_mul,mul_assoc]
      refine (Nat.cast_le.mpr q.2).trans ?_
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (bound i) (by positivity)
    apply (w.thenFixed f ht).congr
    intro i
    rw [notice_eq]
    exact (playing (drive i) (ok i).2 (pos i) (Nat.div_le_self _ _) _ (initially i)).1
  exact (u.fst.pair out).seq (paid_answer x ok ht r p)

end

end NR53.Ordinary.HI
