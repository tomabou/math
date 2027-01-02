import NR53.TieLabOuterSolver
import NR53.InitLabPeriodChosenTrace

/-! Reports at selected prices use the ordinary engine on the actual arrival. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period.Stock.Meter.Chosen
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
variable {rates : ℕ → Mem ℕ} {cut : ℕ → ℕ}

section
open NR53.Branched.Rescan.Period.Bound
variable {e : Stock.Engine F k δ} {x₀ : ℕ → Turn F} {w : ℕ → ℕ}
  {pick : ℕ → Selection p} {rows : ℕ → Selection r} {prices : ℕ → Prices r h}

def ticketAt (e : Stock.Engine F k δ) (x₀ : ℕ → Turn F) (rates : ℕ → Mem ℕ) (w : ℕ → ℕ) (i : ℕ) :=
  ((x₀ i).runChosen (rates i) (w i)).charges e

def requestAt (x₀ : ℕ → Turn F) (rates : ℕ → Mem ℕ) (w : ℕ → ℕ) (i : ℕ) :=
  ((x₀ i).runChosen (rates i) (w i)).request

def surchargeAt (e : Stock.Engine F k δ) (x₀ : ℕ → Turn F) (rates : ℕ → Mem ℕ) (w : ℕ → ℕ) (i : ℕ) :=
  surcharge (ticketAt e x₀ rates w i)

structure Reports (e : Stock.Engine F k δ) (x₀ : ℕ → Turn F) (rates : ℕ → Mem ℕ) (w : ℕ → ℕ)
    (u t : ℕ) (A : Mat F r p) (c : Fin p → ℤ) (Z E : Selection p)
    (pick : ℕ → Selection p) (rows : ℕ → Selection r) (prices : ℕ → Prices r h)
    (n : ℕ) (K : Selection p) (T : Selection r) : Prop where
  link : ∀ i < n, Edge k u t A c Z E (prices i) (pick i) (rows i)
    (prices (i+1)) (pick (i+1)) (rows (i+1)) (requestAt x₀ rates w i) (ticketAt e x₀ rates w i)
  last : SearchStep k u t A c (prices n) Z E (pick n) (rows n) K T
    (requestAt x₀ rates w n) (ticketAt e x₀ rates w n)

/-! All search costs through the last selected displacement. -/
theorem Reports.expenses
    (rep : Reports e x₀ rates w u t A c Z₀ E pick rows prices n K T)
    (p : 32 ≤ k) (a : u^5 ≤ t) (g : t ≤ u^8) (M : ℕ) :
    T.card ≤ (rows 0).card ∧
    Turn.visitTotal x₀ rates w k δ M (surchargeAt e x₀ rates w) n ≤
      feeAt δ u M r (stages (ticketAt e x₀ rates w) n+2) ((rows 0).card-T.card)
        (surchargeAt e x₀ rates w n) := by
  exact period p a g rep.link rep.last

end

/-! Payment at a period boundary after the last call. -/
section
variable {P₀ R₀ C C' : ℝ} {s l₀ w₀ s' l₁ w₁ : ℕ}
open NR53.Branched.Rescan.Period.Bound
variable {e : Stock.Engine F k δ} {x₀ : ℕ → Turn F} {w : ℕ → ℕ}
  {pick : ℕ → Selection p} {rows : ℕ → Selection r} {prices : ℕ → Prices r h}

theorem Reports.tally {base : Fin p → ℤ}
    (rep : Reports e x₀ rates w u t A c Z₀ E pick rows prices n K T)
    (p : 32 ≤ k) (a : u^5 ≤ t) (g : t ≤ u^8)
    (history : Prefix A base X Y b)
    (drop : (rows 0).card-T.card ≤ X.live.card-Y.live.card)
    (prog : Progress u X Y b s) (count : stages (ticketAt e x₀ rates w) n ≤ s+1)
    (finish : Windows u b 1 j) (obs : surchargeAt e x₀ rates w n * u^8 ≤ coins b) :
    Tally A base δ u N P₀ R₀ X Y b j
      (Turn.visitTotal x₀ rates w k δ N (surchargeAt e x₀ rates w) n + P₀ + surchargeAt e x₀ rates w n*R₀) := by
  refine ⟨history,s,1,_,prog,finish,obs,?_⟩
  simp only [invoice,Nat.cast_one,one_mul,mul_one]
  exact add_le_add_left (add_le_add_left ((rep.expenses p a g N).2.trans
    (feeAt_mono (by omega) drop le_rfl)) _) _

end

/-! The post-search continuation does not itself spend a time step. -/
section
open NR53.Branched.Rescan.Period.Bound
variable {e : Stock.Engine F k δ} {x₀ : ℕ → Turn F} {w : ℕ → ℕ}
  {pick : ℕ → Selection p} {rows : ℕ → Selection r} {prices : ℕ → Prices r h}
variable {permit : ℕ → Bool} {K₁ M₀ N₀ rank H : ℕ} {turnCosts : ℕ → ℕ}

section
variable {states : ℕ → Snapshot r p h} {counts : ℕ → NR53.Counts}
  {charge : ℕ → Ticket} {start : ℕ → ℕ}
variable {P₀ R₀ C C' : ℝ} {s l₀ w₀ s' l₁ w₁ : ℕ}

def elapsed (x₀ : ℕ → Turn F) (rates : ℕ → Mem ℕ) (w : ℕ → ℕ) (i : ℕ) :=
  ((x₀ i).runChosen (rates i) (w i)).kit.tick

theorem first_elapsed (start : (x₀ 0).kit.tick = 0) :
    elapsed x₀ rates w 0 = 2*(x₀ 0).steps (w 0) := by
  rw [elapsed,Turn.spent_time,start,zero_add]

theorem elapsed_succ (s : x₀ (i+1) = (x₀ i).afterCall e (rates i) (w i)) :
    elapsed x₀ rates w (i+1) = elapsed x₀ rates w i +
      2*(x₀ (i+1)).steps (w (i+1)) := by
  have eq : (x₀ (i+1)).kit.tick = elapsed x₀ rates w i := by
    rw [s,Turn.afterCall,elapsed]
    split
    · rw [Turn.rearmed_tick]
    · rfl
  rw [elapsed,Turn.spent_time,eq]

/-! Account for all time consumed at the selected sites. -/
structure Clocked (x₀ : ℕ → Turn F) (w : ℕ → ℕ)
    (u n : ℕ) (counts : ℕ → NR53.Counts) : Prop where
  origin : (x₀ 0).kit.tick = 0
  tick : ∀ i ≤ n, u^5*(x₀ i).steps (w i) ≤ (counts i).area

theorem Clocked.bound (h : Clocked x₀ w u n counts)
    (q : Turn.ChosenTrace e x₀ rates cut w permit K₁ M₀ N₀ turnCosts rank H n) :
    u^5*elapsed x₀ rates w n ≤ 2*(accumulated counts (n+1)).area := by
  rw [area]
  suffices ∀ j ≤ n, u^5*elapsed x₀ rates w j ≤ 2*(∑ i ∈ range (j+1), (counts i).area) from
    this n le_rfl
  intro j a
  induction j with
  | zero =>
    rw [first_elapsed h.origin,mul_left_comm,range_one,sum_singleton]
    exact Nat.mul_le_mul_left _ (h.tick 0 (Nat.zero_le _))
  | succ j ih =>
    rw [elapsed_succ (q.next j a),mul_add,mul_left_comm _ 2,sum_range_succ,mul_add 2]
    exact Nat.add_le_add (ih (Nat.le_of_succ_le a)) (Nat.mul_le_mul_left _ (h.tick _ a))

/-! Every interval end is funded by its clock, an observation, or an exit. -/
def Ended (e : Stock.Engine F k δ) (x₀ : ℕ → Turn F) (rates : ℕ → Mem ℕ) (w : ℕ → ℕ) (u n j : ℕ) :=
  u^2 ≤ elapsed x₀ rates w n ∨ (ticketAt e x₀ rates w n).2.1 = true ∨ 0 < j

theorem Ended.funded (p : Ended e x₀ rates w u n j)
    (h : Clocked x₀ w u n counts)
    (q : Turn.ChosenTrace e x₀ rates cut w permit K₁ M₀ N₀ turnCosts rank H n)
    (uk : 0 < u) (obs : surchargeAt e x₀ rates w n * u^8 ≤ coins (counts n)) :
    Windows u (accumulated counts (n+1)) 1 j := by
  by_cases v : 0 < j
  · have := Nat.le_mul_of_pos_left (u^7) v
    unfold Windows
    omega
  obtain rfl := Nat.eq_zero_of_le_zero (not_lt.mp v)
  rcases p with t|m|d
  · exact Windows.clock (h.bound q) t
  · rw [surchargeAt,surcharge,ite_eq_left m,one_mul] at obs
    exact Windows.observed uk (obs.trans (last_coins _ _))
  omega

/-! Joint account of the selected-price searches, motions and restoration. -/
theorem excursion {base : Fin p → ℤ}
    (q : Turn.ChosenTrace e x₀ rates cut w permit K₁ M₀ N₀ (surchargeAt e x₀ rates w) rank H n)
    (rep : Reports e x₀ rates w u t A c Z₀ E pick rows prices n K T)
    (pk : 32 ≤ k) (uk : 0 < u) (a : u^5 ≤ t) (g : t ≤ u^8)
    (plan : ∀ i ≤ n, Prefix A base (states i) (states (i+1)) (counts i))
    (clock : Clocked x₀ w u n counts)
    (progress : ∀ i, i+1 < n → (ticketAt e x₀ rates w i).2.2 = false →
      Progress u (states (i+1)) (states (i+2)) (counts (i+1)) 1)
    (drop : (rows 0).card-T.card ≤ (states 0).live.card-(states (n+1)).live.card)
    (finish : Ended e x₀ rates w u n j)
    (obs : surchargeAt e x₀ rates w n * u^8 ≤ coins (counts n)) :
    Tally A base δ u M₀ P₀ R₀ (states 0) (states (n+1)) (accumulated counts (n+1)) j
      (Turn.visitTotal x₀ rates w k δ M₀ (surchargeAt e x₀ rates w) n + P₀ + surchargeAt e x₀ rates w n*R₀) := by
  have s := history (n:=n+1) (fun i h => plan i (Nat.le_of_lt_succ h))
    (plan 0 (Nat.zero_le _)).origin
  exact rep.tally pk a g s drop (interval_progress plan progress) (counted _ _)
    (finish.funded clock q uk obs) (obs.trans (last_coins _ _))

end

/-! Classify a stopped interval at the actual selected prices. -/
section
variable (q : Turn.ChosenTrace e x₀ rates cut w permit K₁ M₀ N₀ turnCosts rank H n)

section

include q

theorem ended (scale : (x₀ n).scale = u)
    (last : permit n = false ∨ (((x₀ n).runChosen (rates n) (w n)).reversal e).live = 0 → 0 < j) :
    Ended e x₀ rates w u n j := by
  by_cases d : u^2 ≤ elapsed x₀ rates w n
  · exact Or.inl d
  by_cases m : (ticketAt e x₀ rates w n).2.1 = true
  · exact Or.inr (Or.inl m)
  right; right
  apply last
  by_contra! h
  let y := (x₀ n).runChosen (rates n) (w n)
  have b : y.within = true := by
    rw [Turn.within,decide_eq_true_eq,show y.scale = u from
      (Turn.scale_chosen _ _ _).trans scale]
    exact not_le.mp d
  have a : (x₀ n).arrived (w n) = true := by
    cases r : (x₀ n).arrived (w n)
    · exact Bool.noConfusion (b.symm.trans (Turn.chosen_expired r))
    rfl
  have r : (x₀ n).proceedWith e (rates n) (w n) (permit n) = true := by
    refine Turn.proceed_iff.mpr ⟨by simpa using h.1,a,Bool.eq_false_iff.mpr m,?_⟩
    split
    · exact ⟨Nat.pos_of_ne_zero h.2,Or.inl b⟩
    exact b
  exact Bool.noConfusion (q.stopped.symm.trans r)

end

/-! The cutoff test only needs to recognize early unobserved exits. -/
section

include q

theorem ended_if (scale : (x₀ n).scale = u)
    (last : elapsed x₀ rates w n < u^2 → (ticketAt e x₀ rates w n).2.1 = false →
      permit n = false ∨ (((x₀ n).runChosen (rates n) (w n)).reversal e).live = 0 → 0 < j) :
    Ended e x₀ rates w u n j := by
  by_cases d : u^2 ≤ elapsed x₀ rates w n
  · exact Or.inl d
  by_cases m : (ticketAt e x₀ rates w n).2.1 = true
  · exact Or.inr (Or.inl m)
  exact ended q scale (last (not_le.mp d) (Bool.eq_false_iff.mpr m))

end

end

end

end NR53.Branched.Rescan.Period.Stock.Meter.Chosen
