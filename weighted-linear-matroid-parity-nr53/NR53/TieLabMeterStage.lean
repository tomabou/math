import NR53.TieLabStockScreenRate
import NR53.TieLabShrink

/-! Logarithmic potential for repeated calls with unchanged prices and observation scope. -/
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

def maximumDrop (A : Mat F r p) (c : Fin p → ℤ) (D : Prices r h)
    (Z E J : Selection p) (S : Selection r) (u : ℕ) :=
  univ.sup fun x : Selection p × Selection r =>
    if Tight A c D J S x.1 x.2 ∧ mismatch x.1 Z E < u^8 then S.card - x.2.card else 0

def height (A : Mat F r p) (c : Fin p → ℤ) (D : Prices r h)
    (Z E J : Selection p) (S : Selection r) (u : ℕ) :=
  NR53.Branched.Rounds.bits (maximumDrop A c D Z E J S u)

theorem ceiling (v : Tight A c D J I₀ K I₁) (q : mismatch K Z₀ E < u^8) :
    I₀.card - I₁.card ≤ maximumDrop A c D Z₀ E J I₀ u := by
  unfold maximumDrop
  apply le_trans _ (Finset.le_sup (f:=_) (mem_univ (K,I₁)))
  simp [v,q]

theorem capacity :
    height A c D Z₀ E J I₀ u + 1 ≤ factor r := by
  apply Nat.add_le_add_right _ 1
  apply bits_le
  apply Finset.sup_le
  intro a _
  split
  · exact (Nat.sub_le _ _).trans (by simpa using card_le_univ I₀)
  exact Nat.zero_le _

/-! Each unobserved retry halves the maximum remaining loss among small rivals. -/
section
variable (v : SearchStep k u t A c D Z₀ E J I₀ K I₁ z sig)

section

include v

theorem retry (p : 32 ≤ k) (g : t ≤ u^8) (q : sig.2.1 = false) (m : sig.2.2 = true) :
    height A c D Z₀ E K I₁ u + 1 ≤ height A c D Z₀ E J I₀ u := by
  obtain ⟨l,f,pos,de⟩ := v.next m
  have a := ceiling v.out (v.clean l.active q)
  apply bits_lt ((Nat.sub_pos_of_lt de).trans_le a)
  rw [Nat.mul_comm,← Nat.le_div_iff_mul_le (by decide : 0 < 2)]
  apply Finset.sup_le
  intro x _
  split
  next r =>
    obtain ⟨_,s⟩ := l.progress p f r.1 r.2
    have b := ceiling (v.out.trans r.1) r.2
    have := v.cap
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    omega
  exact Nat.zero_le _

end

/-! Cost of an actual ordinary invocation in the middle band. -/
section

include v

theorem units (a : u^5 ≤ t) (g : t ≤ u^8) (j : ℕ) :
    searchUnits k j z ≤ 3*u^14 + 3*(I₀.card-I₁.card)*u^12 + j*u^15 := by
  have m : InMiddle z.2 := by rw [v.same]; exact ⟨rfl,a,g⟩
  have h : Interval.left k z + 2*z.1.profit (invoke k z) = z.1.s :=
    (v.leg a).run.1.volume
  rw [v.start,v.finish] at h
  rw [searchUnits,middle_cost m,show z.2.1 = u from congrArg Prod.fst v.same,
    mul_add (3:ℕ),← mul_assoc 3]
  gcongr
  omega

end

end

/-! An unobserved retry consumes a unit of the logarithmic potential. -/
def group (sig : Ticket) := if sig.2.2 = true then surcharge sig else 1

theorem token (v : SearchStep k u t A c D Z₀ E J I₀ K I₁ z sig)
    (p : 32 ≤ k) (g : t ≤ u^8)
    (small : i₀ + 1 ≤ factor r)
    (keep : sig.2.1 = false → sig.2.2 = true → i₀ ≤ height A c D Z₀ E K I₁ u) :
    i₀ + 1 ≤ height A c D Z₀ E J I₀ u + factor r * group sig := by
  cases m : sig.2.2
  · rw [group,ite_eq_right (by simp [m]),mul_one]
    omega
  cases q : sig.2.1
  · exact le_trans (Nat.add_le_add_right (keep q m) 1)
      ((retry v p g q m).trans (Nat.le_add_right _ _))
  simp only [group,m,ite_true,surcharge,q,mul_one]
  omega

def deposit (u i : ℕ) := 3*u^14*i

def debit (u r n d w : ℕ) := deposit u (factor r*n) + 3*d*u^12 + w*u^15

theorem units_debit (v : SearchStep k u t A c D Z₀ E J I₀ K I₁ z sig)
    (p : 32 ≤ k) (a : u^5 ≤ t) (g : t ≤ u^8)
    (small : i₀ + 1 ≤ factor r)
    (keep : sig.2.1 = false → sig.2.2 = true → i₀ ≤ height A c D Z₀ E K I₁ u) :
    searchUnits k (surcharge sig) z + deposit u i₀ ≤
      deposit u (height A c D Z₀ E J I₀ u) +
      debit u r (group sig) (I₀.card-I₁.card) (surcharge sig) := by
  have h := Nat.mul_le_mul_left (3*u^14) (token v p g small keep)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_add] at h
  have b := units v a g (surcharge sig)
  unfold debit deposit
  omega

/-! Convert operation counts to the same local price as the executed search. -/
def cash (δ : ℝ) (u N b : ℕ) := (b:ℝ) * Interval.rate δ u N * logFactor N

def feeAt (δ : ℝ) (u N r n d w : ℕ) := cash δ u N (debit u r n d w)

theorem cash_mono (h : i ≤ j) : cash δ u N i ≤ cash δ u N j := by
  have q : 0 ≤ Interval.rate δ u N := by unfold Interval.rate Route.multiplier; positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) q)
    (Nat.cast_nonneg _)

theorem cash_add : cash δ u N (i+j) = cash δ u N i + cash δ u N j := by
  simp only [cash,Nat.cast_add,add_mul]

theorem cash_zero (δ : ℝ) (u N : ℕ) : cash δ u N 0 = 0 := by simp [cash]

theorem cash_pos (δ : ℝ) (u N i : ℕ) : 0 ≤ cash δ u N i := by
  rw [← cash_zero δ u N]
  exact cash_mono (Nat.zero_le _)

theorem feeAt_add (δ : ℝ) (u N r i j d f v w : ℕ) :
    feeAt δ u N r (i+j) (d+f) (v+w) =
      feeAt δ u N r i d v + feeAt δ u N r j f w := by
  unfold feeAt
  rw [← cash_add]
  congr 1
  unfold debit deposit
  ring

theorem feeAt_mono {i j d e v w : ℕ} (a : i ≤ j) (b : d ≤ e) (c : v ≤ w) :
    feeAt δ u N r i d v ≤ feeAt δ u N r j e w := by
  apply cash_mono
  unfold debit deposit
  gcongr

/-! Charge one executed step and its remaining logarithmic potential. -/
def saved (δ : ℝ) (u N i : ℕ) := cash δ u N (deposit u i)

theorem single (v : SearchStep k u t A c D Z₀ E J I₀ K I₁ z sig)
    (p : 32 ≤ k) (a : u^5 ≤ t) (g : t ≤ u^8)
    (small : i₀ + 1 ≤ factor r)
    (keep : sig.2.1 = false → sig.2.2 = true → i₀ ≤ height A c D Z₀ E K I₁ u) :
    searchCost k δ N (surcharge sig) z + saved δ u N i₀ ≤
      saved δ u N (height A c D Z₀ E J I₀ u) +
      feeAt δ u N r (group sig) (I₀.card-I₁.card) (surcharge sig) := by
  have e := cash_mono (δ:=δ) (u:=u) (N:=N) (units_debit v p a g small keep)
  rw [cash_add,cash_add] at e
  rw [searchCost,show z.2.1 = u from congrArg Prod.fst v.same]
  exact e

theorem drawn (a : i₀ + 1 ≤ factor r) :
    saved δ u N i₀ ≤ feeAt δ u N r 1 0 0 := by
  apply cash_mono
  simp only [debit,mul_one,mul_zero,zero_mul,add_zero]
  exact Nat.mul_le_mul_left _ (by omega)

/-! Consecutive ordinary calls share their numerical prices during a retry. -/
section

def cleared (sig : Ticket) := if sig.2.2 then 0 else 1

structure Edge (k u t : ℕ) (A : Mat F r p) (c : Fin p → ℤ) (Z E : Selection p)
    (D : Prices r h) (J : Selection p) (S : Selection r)
    (D' : Prices r h) (J' : Selection p) (S' : Selection r)
    (z : Request F) (sig : Ticket) : Prop where
  clear : sig.2.1 = false
  call : SearchStep k u t A c D Z E J S J' S' z sig
  fixed : sig.2.2 = true → D' = D

variable {D' : Prices r h}

theorem Edge.paid (e : Edge k u t A c Z₀ E D J I₀ D' K I₁ z sig)
    (p : 32 ≤ k) (a : u^5 ≤ t) (g : t ≤ u^8) :
    searchCost k δ N (surcharge sig) z + saved δ u N (height A c D' Z₀ E K I₁ u) ≤
      saved δ u N (height A c D Z₀ E J I₀ u) +
      feeAt δ u N r (cleared sig) (I₀.card-I₁.card) 0 := by
  have j : group sig = cleared sig := by simp [group,cleared,surcharge,e.clear]
  have w : surcharge sig = 0 := by simp [surcharge,e.clear]
  refine (single e.call p a g capacity ?_).trans_eq ?_
  · intro _ q
    rw [e.fixed q]
  rw [j,w]

end

/-! Add the two charges, using the actual decrease in residual singletons. -/
section
variable {n₀ n₁ w₀ w₁ : ℕ} {P Q : ℝ}

theorem combine (i j l : ℕ) (d₁ : j ≤ i) (d₂ : l ≤ j) {a b c₀ : ℕ}
    (v : P + saved δ u N b ≤ saved δ u N a + feeAt δ u N r n₀ (i-j) w₀)
    (w : Q + saved δ u N c₀ ≤ saved δ u N b + feeAt δ u N r n₁ (j-l) w₁) :
    P + Q + saved δ u N c₀ ≤
      saved δ u N a + feeAt δ u N r (n₀+n₁) (i-l) (w₀+w₁) := by
  rw [show i-l = i-j+(j-l) by omega, feeAt_add]
  linarith

theorem feeAt_zero (δ : ℝ) (u N r : ℕ) :
    feeAt δ u N r 0 0 0 = 0 := by simp [feeAt,debit,deposit,cash_zero]

end

/-! Telescope the costs before the last search in an exposed period. -/
section
variable {charge : ℕ → Ticket} {task : ℕ → Request F}
  {pick : ℕ → Selection p} {rows : ℕ → Selection r} {prices : ℕ → Prices r h}

def stages (charge : ℕ → Ticket) (n : ℕ) :=
  ∑ i ∈ range n, cleared (charge i)

def subtotal (k : ℕ) (δ : ℝ) (N : ℕ) (task : ℕ → Request F) (charge : ℕ → Ticket) (n : ℕ) :=
  ∑ i ∈ range n, searchCost k δ N (surcharge (charge i)) (task i)

theorem route (p : 32 ≤ k) (a : u^5 ≤ t) (g : t ≤ u^8)
    (links : ∀ i < n, Edge k u t A c Z₀ E (prices i) (pick i) (rows i)
      (prices (i+1)) (pick (i+1)) (rows (i+1)) (task i) (charge i)) :
    (rows n).card ≤ (rows 0).card ∧
    subtotal k δ N task charge n + saved δ u N (height A c (prices n) Z₀ E (pick n) (rows n) u) ≤
      saved δ u N (height A c (prices 0) Z₀ E (pick 0) (rows 0) u) +
      feeAt δ u N r (stages charge n) ((rows 0).card-(rows n).card) 0 := by
  induction n with
  | zero => simp [subtotal,stages,feeAt_zero]
  | succ n ih =>
    obtain ⟨s,q⟩ := ih (fun i h => links i (h.trans (Nat.lt_succ_self _)))
    have e := links n (Nat.lt_succ_self _)
    have d := card_le_card e.call.out.sub
    refine ⟨d.trans s,?_⟩
    have b := combine _ _ _ s d q (e.paid p a g)
    simp only [subtotal,stages,sum_range_succ] at b ⊢
    exact b

end

/-! Settle the opening reserve and the final ordinary call. -/
theorem exit (v : SearchStep k u t A c D Z₀ E J I₀ K I₁ z sig)
    (p : 32 ≤ k) (a : u^5 ≤ t) (g : t ≤ u^8) :
    searchCost k δ N (surcharge sig) z + saved δ u N 0 ≤
      saved δ u N (height A c D Z₀ E J I₀ u) +
      feeAt δ u N r 1 (I₀.card-I₁.card) (surcharge sig) := by
  have h : group sig ≤ 1 := by unfold group surcharge; split_ifs <;> omega
  exact (single v p a g (factor_pos r) (fun _ _ => Nat.zero_le _)).trans
    (add_le_add_right (feeAt_mono h le_rfl le_rfl) _)

theorem opened {P : ℝ} {l : ℕ}
    (h : P + saved δ u N 0 ≤ saved δ u N i +
      feeAt δ u N r (n+1) j l) (k : i + 1 ≤ factor r) :
    P ≤ feeAt δ u N r (n+2) j l := by
  have q := h.trans (add_le_add_left (drawn (δ:=δ) (u:=u) (N:=N) k) _)
  rw [← feeAt_add,zero_add,zero_add,show 1+(n+1)=n+2 by omega] at q
  exact (le_add_of_nonneg_right (cash_pos δ u N _)).trans q

/-! Sum the actual prices using completed inner stages and just two boundary allowances. -/
section
variable {charge : ℕ → Ticket} {task : ℕ → Request F}
  {pick : ℕ → Selection p} {rows : ℕ → Selection r} {prices : ℕ → Prices r h}

theorem period (p : 32 ≤ k) (a : u^5 ≤ t) (g : t ≤ u^8)
    (links : ∀ i < n, Edge k u t A c Z₀ E (prices i) (pick i) (rows i)
      (prices (i+1)) (pick (i+1)) (rows (i+1)) (task i) (charge i))
    (last : SearchStep k u t A c (prices n) Z₀ E (pick n) (rows n)
      K T (task n) (charge n)) :
    T.card ≤ (rows 0).card ∧
    subtotal k δ N task charge (n+1) ≤
      feeAt δ u N r (stages charge n+2) ((rows 0).card-T.card) (surcharge (charge n)) := by
  obtain ⟨s,q⟩ := route (δ:=δ) (N:=N) p a g links
  have d := card_le_card last.out.sub
  refine ⟨d.trans s,?_⟩
  have b := combine _ _ _ s d q (exit last p a g)
  rw [zero_add] at b
  have w := opened b capacity
  rw [subtotal,sum_range_succ]
  exact w

end

/-! Allow period boundaries inside a stage without demanding a new numerical advance. -/
theorem nonincreasing (q : Prefix A c X Y b) : Y.todo ≤ X.todo := by
  induction q with
  | start => exact le_rfl
  | @more Y Z d e q w ih =>
    refine le_trans ?_ ih
    have h := card_le_card (w.account q.account.valid).sub
    unfold todo
    cases w with
    | move => omega
    | tie => exact Nat.add_le_add_left h _
    | watch => exact le_rfl
    | shrink => omega

def Progress (u : ℕ) (X Y : Snapshot r p h) (b : NR53.Counts) (s : ℕ) :=
  (u^6+1)*(s + min Y.todo (3*u^6)) ≤
    (u^6+1)*(b.special + min X.todo (3*u^6)) + b.area

theorem partial_stage (q : Prefix A c X Y b) : Progress u X Y b 0 := by
  have := nonincreasing q
  unfold Progress
  exact le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.le_add_right _ _)

/-! A complete common stage pays for one ordinary clearance. -/
theorem Progress.add (q : Progress u X Y b i) (w : Progress u Y Z f j) :
    Progress u X Z (b.append f) (i+j) := by
  simp only [Progress,NR53.Counts.append,Nat.mul_add] at q w ⊢
  omega

theorem full_stage (q : X.Ready A c) (v : 0 < X.live.card) (full : Completed A K ∅)
    (a : X.live.card ≤ b.area) (l : Y.todo < X.todo) :
    Progress u X Y b 1 :=
  Renew.regular_split q v full a l (u^6)

end NR53.Branched.Rescan.Period.Stock.Meter
