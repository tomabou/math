import NR53.TieLabFeedPower
import NR53.TieLabTotal

/-! Charge the truncated local solver once per occupied column over all components. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Renew.Feed
open Finset Phase Packing Substitute.Pool Ordinary
open NR53.Interval
open Recovery.Extract
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {k : ℕ} {δ : ℝ} {d : Reader F} {r p h u t : ℕ}
variable {a : Settings} {s y : State F}
  {A : Mat F a.1.1 a.1.2} {w : Fin a.1.2 → ℤ} {L : Prices a.1.1 h}
open NR53.Interval.Restarting
variable {c : Fin a.1.2 → ℤ} {n N : ℕ}
open Repair.Actual Phys.Uncut Phys.Uncut.Timeline.Track
variable {issuer : Issuer F} {solver : Sparse.Input F → Sparse.Stage F}
  {E : ℕ} {z : Data F}
open Restart Refill Postorder.Split Contacts.Remap Restitch
variable {T : I → ℝ} {Q : I → ℕ} {m : I → Sheet F} {b : I → Raise.Done F}
  {x : I → Data F} {Y : Sheet F} {out : Raise.Done F}
open Phys.Reader
variable {M : ℕ}

theorem width_bound (z : Rescan.Room a s N) (l : N ≤ M) (E : ℕ) :
    ((width s:ℝ)+1)*((height s:ℝ)+1) ≤ amountDue E a.2.1.1 M := by
  have r := z.row
  have w := z.span
  have t : 1 ≤ (a.2.1.1:ℝ) := Nat.one_le_cast.mpr
    (Nat.pos_of_ne_zero (by intro u; rw [u] at r;simp at r))
  have y : (height s:ℝ)+1 ≤ (a.2.1.1:ℝ)^16 :=
    le_trans (by exact_mod_cast (by omega : height s+1 ≤ a.2.1.1^12))
      (pow_le_pow_right₀ t (by decide : (12:ℕ) ≤ 16))
  have m : (width s:ℝ)+1 ≤ M := by exact_mod_cast (by omega : width s+1 ≤ M)
  rw [mul_comm]
  apply le_trans _ (basic_le E _ _)
  exact (mul_le_mul y m (by positivity) (by positivity)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (Nat.one_le_cast.mpr (logFactor_pos _))))

theorem weight_bound (v : 0 < u) (f : 13*(n+1) ≤ N) (E : ℕ) :
    ((n:ℝ)+1)*Forest.Review.weight E n (u^4+2) ≤ 256*amountDue E u N := by
  have p : 1 ≤ (u:ℝ) := Nat.one_le_cast.mpr v
  have t : ((↑(u^4+2:ℕ):ℝ)+1)^3 ≤ 64*(u:ℝ)^16 := by
    have y : (↑(u^4+2:ℕ):ℝ)+1 ≤ 4*(u:ℝ)^4 := by
      push_cast
      linarith only [one_le_pow₀ (n:=4) p]
    exact (pow_le_pow_left₀ (by positivity) y 3).trans
      (le_trans (le_of_eq (by ring : (4*(u:ℝ)^4)^3 = 64*(u:ℝ)^12))
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p (by decide)) (by norm_num)))

  have a : (n:ℝ)+1 ≤ N := by exact_mod_cast (by omega : n+1 ≤ N)
  have y : (logFactor n:ℝ)+1 ≤ 2*logFactor N := by
    have h := logFactor_mono (show n ≤ N by omega)
    have l := logFactor_pos N
    exact_mod_cast (by omega : logFactor n+1 ≤ 2*logFactor N)
  have l : (logFactor (Observed.allot n):ℝ) ≤ 8*logFactor N := by exact_mod_cast log_le f
  unfold Forest.Review.weight
  refine le_trans (b:=(N:ℝ)*(64*(u:ℝ)^16*(2*logFactor N:ℝ)^2*(8*logFactor N:ℝ)^E))
    (by gcongr) ?_
  unfold amountDue basic
  exact le_of_eq (by ring)

/-! Include the mark scan and the global congruence in the component budget. -/
theorem task_bound (q : InView (survey F) a s N A w L) (l : N ≤ M) (b : 165 ≤ M) (E : ℕ) :
    (task a s).charge E ≤ 733*amountDue E a.2.1.1 M := by
  have x := width_bound q.room l E
  have t := weight_bound q.positive (q.room.span.trans l) E
  have h : (M:ℝ) ≤ amountDue E a.2.1.1 M :=
    ((previous q l b).short twelfth).trans (page_bound E _ _)
  have y : (a.1.2:ℝ) ≤ M := by
    have z := q.room.main
    exact_mod_cast (by omega : a.1.2 ≤ M)
  change 220*((width s:ℝ)+1)*((height s:ℝ)+1) +
    2*((width s:ℝ)+1)*Forest.Review.weight E (width s) (a.2.1.1^4+2) + a.1.2 ≤ _
  linarith only [x,t,y,h]

/-! The same computed price controls the compressed input pass, all local tests and the new article pages. -/
theorem price_le (issuer : Issuer F) (g : Forest.Solves solver)
    (q : InView (survey F) a s N A (markedCost c (marked a)) L)
    (v : observeNow a s = true) (l : N ≤ M) (b : 165 ≤ M) (E : ℕ) :
    price E solver (a,s) ≤ ceiling E a.2.1.1 M := by
  have p := page_bound E a.2.1.1 M
  have r := (previous q l b).short twelfth
  have h : (height s:ℝ) ≤ M := by
    have t := q.room.row.trans (q.room.scale.trans l)
    exact_mod_cast (by omega : height s ≤ M)
  have l₀ : 0 ≤ (height s:ℝ) := Nat.cast_nonneg _
  have f := before_bound q l b
  have t := task_bound q l b E
  obtain ⟨p₀,p₁⟩ := after_bound issuer g q v l b
  unfold price ceiling
  refine max_le (max_le ?_ ?_) (max_le (max_le ?_ ?_) ?_)
  · exact f.trans (mul_le_mul_of_nonneg_left p (by norm_num))
  · exact t.trans (mul_le_mul_of_nonneg_right (by norm_num)
      (l₀.trans (h.trans (r.trans p))))
  · exact p₀.trans (mul_le_mul (by norm_num) p (l₀.trans (h.trans r)) (by norm_num))
  · exact (h.trans (r.trans p)).trans
      (le_mul_of_one_le_left (l₀.trans (h.trans (r.trans p))) (by norm_num))
  exact p₁.trans (mul_le_mul (by norm_num) p (l₀.trans (h.trans r)) (by norm_num))

/-! Closed forms for the price and look-up depth in a run of bounded ambient dimension. -/

theorem lag_le (q : InView (survey F) a s N A w L) :
    lag (a,s) ≤ 8*logFactor N := log_le q.room.span

theorem charged (v : Wide.Service issuer δ (Wide.price δ E) logFactor)
    (d : 0 < δ) (u : δ ≤ 1/2) (g : Forest.Solves solver)
    (e : ∀ i, needed (survey F) (x i)) :
    Paced F (fun i => flatten (x i)) (fun i => snapshot solver (x i))
      (fun i => price E solver (x i)) (fun i => lag (x i)) :=
  paced v d u g (fun i => reduce (e i)) (fun _ => rate ..)

/-! The restored archive has logarithmic read overhead, and its materialized indices fit in one matrix page. -/
theorem book_log {d : Slim.Start F} (f : Rounds.ArchiveSpace r N n p h M)
    (u : d.1.1.1.2.1.1 ≤ 6*p+2) (j : d.1.1.1.1.count ≤ h) :
    Slim.tariff d.1 ≤ 17*logFactor N := by
  have e := Nat.add_le_add ((logFactor_mono u).trans f.books_log)
    ((logFactor_mono j).trans f.logs)
  exact e.trans_eq (by ring)

theorem after_tariff (issuer : Issuer F) (g : Forest.Solves solver)
    (q : InView (survey F) a s N A (markedCost c (marked a)) L)
    (v : observeNow a s = true) (l : N ≤ M) (b : 165 ≤ M) :
    Slim.tariff (stand solver (a,s)).1 ≤ 17*logFactor M := by
  have o := posted issuer g (unpack q) v
  exact book_log (d:=stand solver (a,s)) (following q l b)
    (o.pages.trans (Nat.le_add_right _ 2)) o.count

/-! The retained book uses the linear-in-rank part of the page bound. This applies even between quiet calls. -/
def memory (u N : ℕ) := 499*(u:ℝ)^12*N*(logFactor N:ℝ)^2

theorem memory_le (f : Rounds.ArchiveSpace (u^12) N n p h M) :
    Restart.books n p h (6*p+2) ≤ memory u N := by
  let r := u^12
  have l : (logFactor (6*p+2):ℝ) ≤ logFactor N := Nat.cast_le.mpr f.books_log
  have w : (logFactor N:ℝ) ≤ r*(logFactor N:ℝ) := le_mul_of_one_le_left (by positivity) f.lb
  have q : (logFactor (6*p+2):ℝ)+p ≤ 2*(r*(logFactor N:ℝ)) := by
    unfold r at w ⊢
    linarith only [f.rows.1,f.ht,w,l]
  have k := mul_le_mul f.count_le q (by positivity) (by positivity)
  have b := mul_le_mul f.rows.2 f.widen (by positivity) (by positivity)
  have y := mul_le_mul f.rows.1 l (by positivity) (by positivity)
  have z := mul_le_mul f.count_le y (by positivity) (by positivity)
  have b₀ : (r:ℝ)*N ≤ (r:ℝ)*N*(logFactor N:ℝ)^2 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀
      (Nat.one_le_cast.mpr (logFactor_pos _)))
  unfold Restart.books memory
  unfold r at b₀ k
  rw [Nat.cast_pow] at b₀ b k z
  linarith only [b,k,z,b₀]

structure Shelf (x : Surface F × Packing.IndexStack F) (u N : ℕ) (d : Slim.Start F) : Prop where
  fits : Slim.Fits d
  access : ∀ (r p : ℕ) (l : Answer) (w : ℕ × ℕ × Bool),
    Window.Access (requestAt x.1.1 x.2 r p l w) d
  book : Slim.bookCost d.1 ≤ memory u N
  tariff : Slim.tariff d.1 ≤ 17*logFactor N

end NR53.Branched.Rescan.Renew.Feed
