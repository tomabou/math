import NR53.InitLabPeriodDualKit
import NR53.InitLabPeriodThinReplay
import NR53.InitLabPeriodStripPay
import NR53.OrioleRootReload
import NR53.OrioleRootOwners

/-! The context and stripped copy are regenerated only by paid scans over axes and the bounded prefixes above virtual markers. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Front Phys Restitch Ordinary Recovery.Extract Substitute.Pool
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {m n H N d D t rank : ℕ}
  {y : Cabinet F} {z : Depot F} {b : Addr}
namespace Bound
namespace Kit

section
variable (a : ι → Kit F)

def moveBill (a : Kit F) : ℝ :=
  movePrice a.depot.1.1.1.1.1 a.depot.1.1.1.1.2

theorem paid_box :
    Paid F (render ∘ a) (fun i => (a i).next.box) (moveBill ∘ a) := by
  have h : Budget (moveBill ∘ a) := fun i =>
    (visit_bound _).1.trans ((costs_at_least (Branched.start (a i).depot 1)).trans (one_price _))
  have q := Paid.input (F:=F) (a:=render ∘ a) (T:=moveBill ∘ a)
  have x : Paid F (render ∘ a) (fun i => atDepot (a i).depot) (moveBill ∘ a) :=
    q.fst.fst.snd.pair q.snd.snd.fst
  have u := x.seq (paid_depot (fun i => (a i).depot))
  have t₀ := q.fst.fst.fst.thenFixed (Fixed.var.inc (.num 2)) h
  exact ((t₀.pair u.fst).pair q.fst.snd).pair u.snd

theorem fixed_sheet : Fixed F (sheet (F:=F)) :=
  ((Fixed.var (F:=F) (X:=Kit F)).fst.snd.pair (.num 0)).seq Branched.fixed_start

theorem paid_render (depth : ι → ℕ)
    (h : Budget T)
    (m : ∀ i, ((a i).sheet.1.1.1.1.1.1:ℝ) ≤ T i)
    (l : ∀ i, ∀ j < (a i).stock.1.1.1, (a i).stock.virtual j = true →
      ((a i).sheet.2 j).2.1 ≤ depth i)
    (scan : ∀ i, ((a i).stock.1.1.1:ℝ) * ((depth i+1:ℕ):ℝ) ≤ T i) :
    Paid F (box ∘ a) (render ∘ a) T := by
  have u := Paid.input (F:=F) (a:=box ∘ a) (T:=T)
  have sheet₀ := u.fst.thenFixed fixed_sheet h
  have c := u.fst.snd.fst
  let w := fun i => ((a i).stock,(a i).sheet)
  let thin := fun i => ((a i).stock,Uncut.thin (a i).sheet)
  have p := (c.pair sheet₀).seq (Stock.pay_strip w depth h l scan)
  have q := (c.pair u.snd).seq (Stock.pay_strip thin depth h l scan)
  have v := (p.pair u.fst.snd.snd.snd.snd).seq
    (Bottom.paid_refresh (fun i => ((a i).stock.strip (a i).sheet,(a i).table)) h m)
  have y₁ := sheet₀.seq (Bottom.paid_names _ h m)
  exact u.fst.pair ((v.pair (u.fst.snd.snd.snd.fst.pair y₁)).pair
    (u.snd.pair (q.congr fun i => Stock.strip_thin _ _)))

end

/-! Pay a single movement, resetting both headers and reading the bounded visible prefixes, at the row scale of the original instance. -/
section

structure Quota (a : Kit F) (u N : ℕ) : Prop where
  positive : 1 ≤ u
  space : 1 ≤ N
  width : a.depot.1.1.1.1.1 ≤ N
  rows : a.depot.1.1.1.1.2 ≤ u^12
  nextWidth : a.next.sheet.1.1.1.1.1.1 ≤ N
  stop : a.next.stock.1.1.1 ≤ N
  depth : ∀ i < a.next.stock.1.1.1, a.next.stock.virtual i = true →
    (a.next.sheet.2 i).2.1 ≤ 8*u^12

variable {u : ℕ} {a : Kit F} (q : Quota a u N)
include q

theorem Quota.pos : 1 ≤ (u:ℝ)^12 * N :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (Nat.one_le_cast.mpr q.positive))
    (Nat.one_le_cast.mpr q.space)

theorem Quota.move : a.moveBill ≤ 18*((u:ℝ)^12*N) := by
  have r : (a.depot.1.1.1.1.2:ℝ) ≤ (u:ℝ)^12 := by exact_mod_cast q.rows
  have s : (a.depot.1.1.1.1.1:ℝ) ≤ N := Nat.cast_le.mpr q.width
  have k : 1 ≤ (u:ℝ)^12 := one_le_pow₀ (Nat.one_le_cast.mpr q.positive)
  have j : 1 ≤ (N:ℝ) := Nat.one_le_cast.mpr q.space
  unfold moveBill movePrice
  calc
    _ ≤ 3*(2*(N:ℝ))*(3*(u:ℝ)^12) := by gcongr <;> linarith
    _ = _ := by ring

theorem Quota.axes : (a.next.sheet.1.1.1.1.1.1:ℝ) ≤ (u:ℝ)^12*N :=
  (Nat.cast_le.mpr q.nextWidth).trans
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ (Nat.one_le_cast.mpr q.positive)))

theorem Quota.strip :
    (a.next.stock.1.1.1:ℝ) * ((8*u^12+1:ℕ):ℝ) ≤ 18*((u:ℝ)^12*N) := by
  have h : 1 ≤ (u:ℝ)^12 := one_le_pow₀ (Nat.one_le_cast.mpr q.positive)
  push_cast
  calc
    _ ≤ (N:ℝ)*(18*(u:ℝ)^12) :=
      mul_le_mul (Nat.cast_le.mpr q.stop) (by linarith) (by positivity) (by positivity)
    _ = _ := by ring

omit q in
theorem program {u N : ι → ℕ} (a : ι → Kit F)
    (e : ∀ i, Quota (a i) (u i) (N i)) :
    Paid F (render ∘ a) (fun i => (a i).next.render) (fun i => (u i:ℝ)^12*N i) := by
  let T := fun i => 18*((u i:ℝ)^12*N i)
  have h : Budget T := fun i => by dsimp [T]; linarith [(e i).pos]
  have g := (paid_box a).mono (U:=T) (fun i => (e i).move)
  have r := paid_render (fun i => (a i).next) (fun i => 8*u i^12) h
    (fun i => by dsimp [T]; linarith [(e i).axes,(e i).pos])
    (fun i => (e i).depth) (fun i => (e i).strip)
  exact (g.seq r).grow 18 (by intro i; norm_num [T])

end

end Kit
end Bound

end NR53.Branched.Rescan.Period
