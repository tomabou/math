import NR53.TieLabMeterFinal

/-! Recover the same tight exchange for any returned basis of the same marked cost. -/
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
  {I₀ I₁ : Selection r} {J E Z₀ : Selection p}
  {D : Prices r h}
open scoped Classical
open NR53.Branched.Rounds (bits bits_le bits_lt)
variable {T U : Selection r} {R : Selection p} {n i₀ : ℕ}

theorem equivalent (v : Tight A c D J I₀ K T)
    (basis : Completed A R T) (eq : NR53.cost c R = NR53.cost c K) :
    Tight A c D J I₀ R T := by
  refine ⟨basis,v.sub,?_⟩
  have e := v.exactCost
  unfold slack potential at e ⊢
  rw [eq]
  exact e

theorem replacement (v : SearchStep k u t A c D Z₀ E J I₀ K T z sig)
    (basis : Completed A R T) (eq : NR53.cost c R = NR53.cost c K) :
    Tight A c D J I₀ R T ∧
      (sig.2.2 = false → Exhausted A c D R T) := by
  have m := equivalent v.out basis eq
  exact ⟨m,fun q => MaxTie.exhausted ⟨m,(v.maximum q).2⟩⟩

theorem price_fixed (x : Feasible A c D J T)
    (y : Feasible A c D R T) : NR53.cost c R = NR53.cost c J :=
  le_antisymm (y.fixed x.basis) (x.fixed y.basis)

def returned (X : Snapshot r p h) (R : Selection p) (T : Selection r)
    (E : Selection p) (u : ℕ) :=
  Restarting.seen (Restarting.after X R T) E (u^8)

def receipt (X : Snapshot r p h) (R : Selection p) (T : Selection r)
    (E : Selection p) (u : ℕ) :=
  Restarting.count (Restarting.after X R T) E (u^8)

/-! Observation bits and mark changes use only the original visible scope. -/
section
variable (v : SearchStep k u t A (markedCost c X.marks) X.dual X.marks E
    X.chosen X.live K T z sig)
    (a : u^5 ≤ t) (basis : Completed A R T)
    (eq : NR53.cost (markedCost c X.marks) R = NR53.cost (markedCost c X.marks) K)
    (mask : R ∩ E = K ∩ E)

include v a mask

theorem watch_iff : sig.2.1 = true ↔ u^8 ≤ mismatch R X.marks E := by
  rw [v.watched,and_iff_right a,mismatch,mismatch,mask]

theorem mark_eq :
    (returned X R T E u).marks = if sig.2.1 then align R X.marks E else X.marks := by
  change repair R X.marks E (u^8) = _
  simp only [repair,watch_iff v a mask]

theorem change_count :
    surcharge sig * u^8 ≤ coins (receipt X R T E u) := by
  change _ ≤ Interval.marks X.marks (repair R X.marks E (u^8))
  rw [Interval.pay]
  simp only [surcharge,watch_iff v a mask,exceed]
  split <;> simp_all

theorem after_change :
    Observe R X.marks (returned X R T E u).marks := by
  rw [mark_eq v a mask]
  split
  · exact observe_align ..
  simp [Observe]

end

/-! Settle the final call after recovering hidden labels and repricing. -/
section

structure Posted (A : Mat F r p) (c : Fin p → ℤ) (X : Snapshot r p h) (R : Selection p)
    (T : Selection r) (E : Selection p) (u : ℕ) (sig : Ticket) : Prop where
  history : Prefix A c X (returned X R T E u) (receipt X R T E u)
  credit : surcharge sig * u^8 ≤ coins (receipt X R T E u)
  mark : (returned X R T E u).marks = if sig.2.1 then align R X.marks E else X.marks
  done : sig.2.2 = false →
    Exhausted A (markedCost c (returned X R T E u).marks) X.dual R T

variable (v : SearchStep k u t A (markedCost c X.marks) X.dual X.marks E
    X.chosen X.live K T z sig)
    (a : u^5 ≤ t) (basis : Completed A R T)
    (eq : NR53.cost (markedCost c X.marks) R = NR53.cost (markedCost c X.marks) K)
    (mask : R ∩ E = K ∩ E)
include v a basis eq mask

theorem restored (h : X.valid A c) : Posted A c X R T E u sig := by
  obtain ⟨j,m⟩ := replacement v basis eq
  have g : Prefix A c X (Restarting.after X R T) NR53.Counts.zero :=
    (Prefix.start h).more (.tie j)
  refine ⟨?_,change_count v a mask,mark_eq v a mask,
    fun q => (m q).observe g.account.valid (after_change v a mask)⟩
  have z := concat g (Restarting.watch g.account.valid E (u^8))
  simpa only [returned,receipt,NR53.Counts.append,NR53.Counts.zero,zero_add,Restarting.count] using z

end

/-! Accumulate the true numerical transitions across a contiguous run. -/
section
variable {states : ℕ → Snapshot r p h} {counts : ℕ → NR53.Counts}
  {charge : ℕ → Ticket} {start : ℕ → ℕ}

def accumulated (b : ℕ → NR53.Counts) : ℕ → NR53.Counts
  | 0 => NR53.Counts.zero
  | n+1 => (accumulated b n).append (b n)

theorem area (n : ℕ) (b : ℕ → NR53.Counts) :
    (accumulated b n).area = ∑ i ∈ range n, (b i).area := by
  induction n with
  | zero => simp [accumulated,NR53.Counts.zero]
  | succ n ih => rw [accumulated,NR53.Counts.append,ih,sum_range_succ]

theorem last_coins (n : ℕ) (b : ℕ → NR53.Counts) :
    coins (b n) ≤ coins (accumulated b (n+1)) := by
  simp only [accumulated,coins,NR53.Counts.append]
  omega

theorem history (q : ∀ i < n, Prefix A c (states i) (states (i+1)) (counts i))
    (v : (states 0).valid A c) :
    Prefix A c (states 0) (states n) (accumulated counts n) := by
  induction n with
  | zero => exact .start v
  | succ n ih =>
    exact concat (ih (fun i h => q i (h.trans (Nat.lt_succ_self _)))) (q n (Nat.lt_succ_self _))

/-! An arriving search after a non-retry starts a new common stage. -/
theorem counted (charge : ℕ → Ticket) (n : ℕ) :
    stages charge n ≤ stages charge (n-1)+1 := by
  cases n with
  | zero => simp [stages]
  | succ n =>
    rw [Nat.succ_sub_one,stages,stages,sum_range_succ]
    unfold cleared
    split <;> omega

theorem advancing (q : Prefix A c X Y b)
    (v : sig.2.2 = false → Progress u X Y b 1) :
    Progress u X Y b (cleared sig) := by
  cases g : sig.2.2
  · simpa [cleared,g] using v g
  simpa [cleared,g] using partial_stage (u:=u) q

theorem starts (X : Snapshot r p h) (u : ℕ) :
    Progress u X X NR53.Counts.zero 0 := by simp [Progress,NR53.Counts.zero]

/-! The first and last searches require no advancement witness. -/
theorem interval_progress
    (q : ∀ i ≤ n, Prefix A c (states i) (states (i+1)) (counts i))
    (v : ∀ i, i+1 < n → (charge i).2.2 = false →
      Progress u (states (i+1)) (states (i+2)) (counts (i+1)) 1) :
    Progress u (states 0) (states (n+1)) (accumulated counts (n+1)) (stages charge (n-1)) := by
  have g : ∀ j ≤ n, Progress u (states 0) (states j) (accumulated counts j)
      (stages charge (j-1)) := by
    intro j h
    induction j with
    | zero =>
      simpa [accumulated,stages] using starts (states 0) u
    | succ i ih =>
      have r := ih (Nat.le_of_succ_le h)
      have y := q i (Nat.le_of_succ_le h)
      cases i with
      | zero =>
        simpa [accumulated,stages] using r.add (partial_stage y)
      | succ i =>
        have w := advancing y (v i h)
        simp only [Nat.succ_sub_one] at r ⊢
        rw [stages,sum_range_succ]
        exact r.add w
  exact (g n le_rfl).add (partial_stage (q n le_rfl))

end

/-! Pay for an observation-only period at the same mark threshold. -/
section
variable {P₀ R₀ C C' : ℝ} {s l₀ w₀ s' l₁ w₁ : ℕ}

theorem Tally.repair_open (q : Prefix A c X Y b)
    (uk : 0 < u) (a : u^8 ≤ coins b) :
    Tally A c δ u N P₀ R₀ X Y b 0 (P₀+R₀) := by
  refine ⟨q,0,1,1,partial_stage q,Windows.observed uk a,by simpa using a,?_⟩
  simp only [invoice,Nat.cast_one,one_mul]
  exact add_le_add_left (le_add_of_nonneg_left (cash_pos δ u N _)) _

/-! Initial observation and numerical gaps without ordinary calls. -/
theorem Tally.observed (v : X.valid A c) (uk : 0 < u)
    (d : u^8 ≤ mismatch X.chosen X.marks E) :
    Tally A c δ u N P₀ R₀ X (Restarting.seen X E (u^8))
      (Restarting.count X E (u^8)) 0 (P₀+R₀) := by
  apply Tally.repair_open (Restarting.watch v E _) uk
  change _ ≤ Interval.marks X.marks (Interval.repair X.chosen X.marks E (u^8))
  rw [Interval.pay,exceed,ite_eq_left d]
  exact d

end

end NR53.Branched.Rescan.Period.Stock.Meter
