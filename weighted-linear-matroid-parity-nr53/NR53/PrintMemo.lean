import NR53.PrintFixed
import NR53.PrintSearch

/-! Compute a visibility cutoff and the last participating record by bounded linear scans of the short directory. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Bands.Level.Print
open Finset Matrix Module Skew Skew.Hubs Front Wedge Classical Packing
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y : Type}
  {z : X → Cabinet F} {a : X → Index} {f : X → File F}
  {u v : X → Roll.Addr} {i j e b k l : X → ℕ} {r s : X → Bool}
  {P Q : X → Prop} [DecidablePred P] [DecidablePred Q]
  {A : I → ℝ} {y : I → X}

theorem cost_participates (u : Fixed F z) (v : Fixed F a) (h : Fixed F i) (l : Fixed F j) :
    Fixed F (fun x => participates (z x) (a x) (i x) (j x)) := by
  have r := v.snd.get l
  exact (fixed_apart u h r.snd.snd.snd r.snd.fst).neg

theorem paid_lag (v : Fixed F a) (h : Fixed F i) (l : Fixed F j) (y : I → X)
    (u : Budget A) (b : ∀ t, ((a (y t)).1:ℝ) ≤ A t) :
    Paid F y (fun t => lag (a (y t)) (i (y t)) (j (y t))) A := by
  have m := Fixed.var (F:=F) (X:=(X × ℕ) × ℕ)
  have n := m.fst.fst
  have r := (n.seq v.snd).get m.fst.snd
  have s := cost_and (r.snd.snd.snd.eq (n.seq h)) (r.snd.snd.fst.lt (n.seq l))
  exact Fixed.payScan v.fst (.num 0) (Fixed.by_test s (fixed_max m.snd r.snd.snd.fst) m.snd)
    y u b

theorem paid_low (w : Fixed F z) (v : Fixed F a) (h : Fixed F i) (y : I → X)
    (u : Budget A) (b : ∀ t, ((a (y t)).1:ℝ) ≤ A t) :
    Paid F y (fun t => lowSlot (z (y t)) (a (y t)) (i (y t))) A := by
  have m := Fixed.var (F:=F) (X:=X × ℕ)
  have r := (m.fst.seq v.snd).get m.snd
  exact Fixed.argmax v.fst
    (cost_participates (m.fst.seq w) (m.fst.seq v) (m.fst.seq h) m.snd)
    r.snd.fst.asInt y u b

theorem paid_latest (w : Fixed F z) (v : Fixed F a) (h : Fixed F i) (y : I → X)
    (u : Budget A) (b : ∀ t, ((a (y t)).1:ℝ) ≤ A t) (d : ∀ t, i (y t) < width (z (y t)))
    (e : ∀ t, search (z (y t)) ≤ A t) :
    Paid F y (fun t => latest (z (y t)) (a (y t)) (i (y t))) A := by
  have l := paid_low w v h y u b
  have m := Fixed.var (F:=F) (X:=X × ℕ)
  have r := (m.fst.seq v.snd).get m.snd
  have p := m.fst.seq w
  have j := m.fst.seq h
  have c := (Paid.input.pair l).thenFixed (p.pair (j.pair r.snd.snd.snd)) u
  have g := c.seq ((paid_boundary _ _ _).mono (fun t =>
    (Nat.cast_le.mpr (logFactor_mono (Nat.succ_le_succ (single_depth (d t))))).trans (e t)))
  have q := Fixed.var (F:=F) (X:=(X × ℕ) × ℕ)
  have f := (m.snd.lt (m.fst.seq v.fst)).both (cost_participates p (m.fst.seq v) j m.snd)
  exact ((Paid.input.pair l).pair g).thenFixed
    ((q.fst.seq f).branch (cost_min (q.fst.seq r.snd.snd.fst) q.snd) (.num 0)) u

/-! Elementary bounds for tabulating information for every original axis and every distinct compressed pair. -/
section

def perAxis (x : Cabinet F) : ℝ := capacity x * search x

theorem per_ge (x : Cabinet F) : search x ≤ perAxis x := by
  have t : 1 ≤ capacity x := by unfold capacity;omega
  exact le_mul_of_one_le_left (zero_le_one.trans (search_pos x)) (by exact_mod_cast t)

theorem per_pos (x : Cabinet F) : 1 ≤ perAxis x := (search_pos x).trans (per_ge x)

theorem partition (x : Cabinet F) : rate x = scanRate x * perAxis x := by
  change (capacity x:ℝ) * (search x * scanRate x) = _
  unfold perAxis
  ring

theorem axis_part (x : Cabinet F) : (width x:ℝ) * perAxis x ≤ rate x := by
  rw [partition]
  exact mul_le_mul_of_nonneg_right (width_le x) (zero_le_one.trans (per_pos _))

variable {x : Cabinet F} {n : ℕ} (p : Sound n x)
include p

theorem record_per : ((directory x).1:ℝ) ≤ perAxis x := by
  have h : (directory x).1 ≤ capacity x := by
    unfold capacity
    have := (complete p).bound
    omega
  exact (Nat.cast_le.mpr h).trans (le_mul_of_one_le_right (by positivity) (search_pos x))

theorem record_part : ((directory x).1:ℝ) * perAxis x ≤ 4 * rate x := by
  rw [partition,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans (per_pos _))
  have t := Nat.cast_le (α:=ℝ) |>.mpr (complete p).bound
  push_cast at t
  unfold scanRate
  linarith only [t,Nat.cast_nonneg (α:=ℝ) (width x)]

end

/-! Tabulate the scalars for all real axes and for all exposed heads. Both loops fit the directory construction bound. -/
section
variable (n : I → ℕ) (x : I → Cabinet F) (p : ∀ t, Sound (n t) (x t))

include p

theorem paid_memo :
    Paid F (fun t => (x t,directory (x t))) (fun t => file (x t)) (fun t => rate (x t)) := by
  let a := fun t => (x t,directory (x t))
  let m := fun t => width (x t)
  let l := fun t => (directory (x t)).1
  let X := Cabinet F × Index
  have g := Fixed.var (F:=F) (X:=X)
  have w := Fixed.var (F:=F) (X:=X × ℕ)
  have b : Budget (fun t => rate (x t)) := fun _ => rate_ge _
  have h : Budget (fun t => perAxis (x t)) := fun _ => per_pos _
  have u : Paid F a (fun t => (file (x t)).2.2.2.1) (fun t => rate (x t)) := by
    let z := fun j : Tick m => (a j.1,j.2.val)
    have d := h.pull (fun j : Tick m => j.1)
    have q : ∀ j : Tick m, (l j.1:ℝ) ≤ perAxis (x j.1) := fun _ => record_per (p _)
    have ar := paid_low w.fst.fst w.fst.snd w.snd z d q
    have ac := paid_latest w.fst.fst w.fst.snd w.snd z d q (fun i => i.2.isLt) (fun _ => per_ge _)
    have aw := paid_lag w.fst.snd w.snd ((fixed_depth w.fst.fst w.snd).inc (.num 2)) z d q
    refine Paid.tabulate (n:=m) (f:=fun t i => (pick (x t) i,extent (x t) i,
        lag (directory (x t)) i (depth (x t) i+2))) b h 1 ?_
      ((fixed_width g.fst).paid a b)
      (((Fixed.num 0).pair ((Fixed.num 0).pair (.num 0))).paid a b) (ar.pair (ac.pair aw))
    exact fun t => by rw [Nat.cast_one,one_mul];exact axis_part _
  have v : Paid F a (fun t => (file (x t)).2.2.2.2) (fun t => rate (x t)) := by
    let z := fun j : Tick l => (a j.1,j.2.val)
    have d := h.pull (fun j : Tick l => j.1)
    have r := w.fst.snd.snd.get w.snd
    have aw := paid_lag w.fst.snd r.snd.snd.snd r.snd.snd.fst z d
      (fun j => record_per (p _))
    refine Paid.tabulate (n:=l) (f:=fun t e => lag (directory (x t)) (pivotOf (x t) e)
      (endAt (x t) e)) b h 4 ?_ (g.snd.fst.paid a b) ((Fixed.num 0).paid a b) aw
    intro t
    simpa only [Nat.cast_ofNat] using record_part (p t)
  exact ((g.snd.fst.inc (.num 1)).paid a b).pair
    ((g.fst.paid a b).pair ((g.snd.paid a b).pair (u.pair v)))

theorem paid_file : Paid F x (fun t => file (x t)) (fun t => rate (x t)) := by
  have l := paid_directory x (fun i => (p i).bound.trans_eq (p i).dim.symm)
  exact (Paid.input.pair l).seq (paid_memo n x p)

end

end NR53.Phys.Bands.Level.Print
