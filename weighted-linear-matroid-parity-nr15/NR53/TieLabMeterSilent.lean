import NR53.TieLabMeterBoundaries
import NR53.InitLabPeriodRepeatPrice
import NR53.InitLabPeriodRepeatLoop

/-! One payment scale for ordinary calls, period boundaries, and repricing. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period.Stock.Meter
open Finset Snapshot Phase Packing Substitute.Pool Ordinary
open NR53.Interval NR53.Interval.Restarting
open Recovery.Extract NR53.Rack
variable {F : Type} [Field F] [DecidableEq F]
  {k u N r p h j : ℕ} {δ : ℝ} {z : Request F}
  {A : Mat F r p} {c : Fin p → ℤ} {X Y Z : Snapshot r p h}
  {b f : NR53.Counts} {x y : List (Request F)} {K : Selection p}
variable {t i j₀ L z₀ : ℕ} {d : Bool} {sig : Ticket}
  {l : Answer} {a : Settings} {I₀ I₁ : Selection r} {J E Z₀ : Selection p}
  {D : Prices r h}
open scoped Classical
open NR53.Branched.Rounds (bits bits_le bits_lt)
variable {T U : Selection r} {R : Selection p} {n i₀ : ℕ}

section
variable {P₀ R₀ C C' : ℝ} {s l₀ w₀ s' l₁ w₁ : ℕ}

def invoice (δ : ℝ) (u M r : ℕ) (P₀ R₀ : ℝ) (s l w d : ℕ) :=
  feeAt δ u M r (s+3*l) d w + l*P₀ + w*R₀

theorem invoice_add {d₁ d₂ : ℕ} :
    invoice δ u N r P₀ R₀ (s+s') (l₀+l₁) (w₀+w₁) (d₁+d₂) =
      invoice δ u N r P₀ R₀ s l₀ w₀ d₁ + invoice δ u N r P₀ R₀ s' l₁ w₁ d₂ := by
  unfold invoice
  rw [show s+s'+3*(l₀+l₁)=s+3*l₀+(s'+3*l₁) by omega,feeAt_add]
  push_cast
  ring

theorem invoice_mono {d₁ d₂ : ℕ} (p : 0 ≤ P₀) (q : 0 ≤ R₀)
    (a : s ≤ s') (b : l₀ ≤ l₁) (c : w₀ ≤ w₁) (d : d₁ ≤ d₂) :
    invoice δ u N r P₀ R₀ s l₀ w₀ d₁ ≤ invoice δ u N r P₀ R₀ s' l₁ w₁ d₂ :=
  add_le_add (add_le_add (feeAt_mono (by omega) d c)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr b) p))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr c) q)

/-! Add consecutive cost summaries using the genuine loss of live singletons. -/
structure Totals (δ : ℝ) (u M : ℕ) (P₀ R₀ : ℝ) (X Y : Snapshot r p h)
    (b : NR53.Counts) (j s l w : ℕ) (C : ℝ) : Prop where
  progress : Progress u X Y b s
  windows : Windows u b l j
  repairs : w*u^8 ≤ coins b
  cost : C ≤ invoice δ u M r P₀ R₀ s l w (X.live.card-Y.live.card)

theorem Totals.add (v : Totals δ u N P₀ R₀ X Y b i s l₀ w₀ C)
    (w : Totals δ u N P₀ R₀ Y Z f j s' l₁ w₁ C')
    (a : Y.live ⊆ X.live) (d : Z.live ⊆ Y.live) :
    Totals δ u N P₀ R₀ X Z (b.append f) (i+j) (s+s') (l₀+l₁) (w₀+w₁) (C+C') := by
  refine ⟨v.progress.add w.progress,v.windows.add w.windows,?_,?_⟩
  · have := v.repairs
    have := w.repairs
    simp only [Nat.add_mul,coins,NR53.Counts.append] at *
    omega
  have := card_le_card a
  have := card_le_card d
  rw [show X.live.card-Z.live.card = X.live.card-Y.live.card+(Y.live.card-Z.live.card)
    by omega,invoice_add]
  exact add_le_add v.cost w.cost

/-! Attach those summaries to numerical prefixes of the same execution. -/
structure Tally (A : Mat F r p) (c : Fin p → ℤ) (δ : ℝ) (u M : ℕ) (P₀ R₀ : ℝ)
    (X Y : Snapshot r p h) (b : NR53.Counts) (j : ℕ) (C : ℝ) : Prop where
  history : Prefix A c X Y b
  price : ∃ s l w, Totals δ u M P₀ R₀ X Y b j s l w C

theorem Tally.add (v : Tally A c δ u N P₀ R₀ X Y b i C)
    (w : Tally A c δ u N P₀ R₀ Y Z f j C') :
    Tally A c δ u N P₀ R₀ X Z (b.append f) (i+j) (C+C') := by
  obtain ⟨s,l,w₀,a⟩ := v.price
  obtain ⟨s',l',w₁,d⟩ := w.price
  exact ⟨concat v.history w.history,_,_,_,a.add d v.history.account.sub w.history.account.sub⟩

/-! Close an uncharged numerical prefix, including a special motion paid separately. -/
theorem Tally.silent (q : Prefix A c X Y b) :
    Tally A c δ u N P₀ R₀ X Y b 0 0 := by
  refine ⟨q,0,0,0,partial_stage q,?_,?_,?_⟩
  · simp [Windows]
  · simp
  simp only [invoice,Nat.cast_zero,zero_mul,add_zero]
  exact cash_pos δ u N _

theorem Tally.start (q : X.valid A c) :
    Tally A c δ u N P₀ R₀ X X NR53.Counts.zero 0 0 :=
  .silent (.start q)

end

/-! Bound internal completed stages from their progress and charged area. -/
theorem Progress.frequency (q : Progress u X Y b i)
    (uk : 0 < u) (sz : r ≤ u^12) (a : b.area ≤ 15000*r*logFactor r)
    (m : b.special ≤ 96*logFactor r) : i ≤ 15099*u^6*logFactor r := by
  have p := logFactor_pos r
  have z := q
  unfold Progress at z
  have e : b.special ≤ 96*u^6*logFactor r := by
    exact m.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (pow_pos uk _)))
  have h : min X.todo (3*u^6) ≤ 3*u^6*logFactor r :=
    (min_le_right _ _).trans (Nat.le_mul_of_pos_right _ p)
  refine le_of_mul_le_mul_left ?_ (Nat.succ_pos (u^6))
  calc
    _ ≤ (u^6+1)*(b.special+min X.todo (3*u^6)) + b.area :=
      le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) z
    _ ≤ (u^6+1)*(96*u^6*logFactor r+3*u^6*logFactor r) +
        15000*(u^6+1)*u^6*logFactor r := by
      refine Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add e h)) (a.trans ?_)
      calc
        _ ≤ 15000*u^12*logFactor r := by gcongr
        _ = 15000*u^6*u^6*logFactor r := by ring
        _ ≤ _ := by gcongr; omega
    _ = _ := by rw [Nat.succ_eq_add_one]; ring

end NR53.Branched.Rescan.Period.Stock.Meter
