import NR53.TieLabMidDispatch
import NR53.TieLabFeedFinal

/-! Compute the sparse labels and the reduced job from the original request. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle
open Front Phys Phys.Reader Branched Ordinary Phase
open Postorder Postorder.Split Postorder.Split.Pages.Compressed
open Contacts.Remap NR53.Repair.Actual.Forest Branched.Rescan.Renew
open Phys.Reader.Collect.Balance

section
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {z : I → Cabinet F} {x : I → Tableau F} {m : I → ℕ} {U : I → ℝ}
  {δ : ℝ} {n d p : ℕ}
open Phys.Uncut Phys.Uncut.Timeline.Track
variable {s : Raise.Batch F} {a : I → Raise.Batch F} {E : ℕ}
  {issuer : Issuer F} {solver : Sparse.Input F → Sparse.Stage F}
variable {η : ℝ} {T : ℕ} {t : ℝ} {q : ℕ} {Q : I → ℕ}
  {t₀ : I → ℕ} {α : I → Pencil F} {L : I → Mem ℕ}
  {a₀ : Pencil F} {labels : Mem ℕ} {c₀ : Cabinet F} {x₀ : Tableau F}
variable {r₀ p₀ j cap₀ : I → ℕ} {old newer : I → Mem Bool}
  {v : I → Addr} {l : I → Answer} {b₀ : I → Depot F}
variable {r cap : ℕ} {D : Depot F} {v₀ : Addr} {answer : Answer}
  {Y : Cabinet F × Tableau F} {mark newer₀ : Mem Bool}
variable (e : ∀ i, Bill solver δ E (r₀ i) (p₀ i) (t₀ i) (cap₀ i) (old i)
    (newer i) (b₀ i) (v i) (l i) (x i) (U i) (Q i)) (h : 0 < δ)

section

include e h

set_option maxHeartbeats 480000 in
theorem paid_routing :
    Paid F (fun i => send (r₀ i) (p₀ i) (t₀ i) (cap₀ i)
      (old i) (newer i) (b₀ i) (v i) (l i) (x i))
      (fun i => pending (r₀ i) (p₀ i) (t₀ i) (cap₀ i)
        (old i) (newer i) (b₀ i) (v i) (l i) (x i)) U := by
  let src := fun i => send (r₀ i) (p₀ i) (t₀ i) (cap₀ i)
    (old i) (newer i) (b₀ i) (v i) (l i) (x i)
  have t : Budget U := fun i => (e i).mid.budget
  have w := fun i => (e i).mid.width h
  have y := Paid.input (F:=F) (a:=src) (T:=U)
  have s := y.snd.snd.snd
  have ns := s.fst.fst.fst.fst.fst
  have ts := y.snd.fst
  have a₀ := (s.fst.pair ts.fst).seq
    ((Pencil.paid_descent _).mono (fun i => (e i).descent))
  have L := (y.fst.pair (s.fst.pair (s.snd.fst.pair s.snd.snd.fst))).seq
    (paid_roots t w (fun i => (e i).pairs) (fun i => (e i).ranks) v l)
  have z := a₀.thenFixed (Pencil.fixed_cabinet Fixed.var) t
  have q₁ := ns.pair (y.fst.snd.pair ts.snd)
  have q₂ := s.snd.fst.pair y.snd.snd.fst
  have g := (q₁.pair (q₂.pair (z.pair s.snd.snd.snd))).seq
    (paid_batch h (fun i => (e i).checked.lower.reader)
      (fun i => (e i).mid.first) w (fun i => (e i).mid.tape)
      (fun i => (b₀ i).1.1.1.1.2) p₀ cap₀ v old newer)
  exact (ns.fst.pair ts.fst).pair ((a₀.pair s.snd.snd.snd).pair (L.pair g))

end

/-! Execute both passes of the middle-band adjustment with one costed program. -/
section

include e h

set_option maxHeartbeats 560000 in
theorem paced_report (v₀ : Wide.Service issuer η (Wide.price η E) logFactor)
    (d₀ : 0 < η) (u : η ≤ 1/2) (g : Solves solver) :
    Paced F (fun i => send (r₀ i) (p₀ i) (t₀ i) (cap₀ i)
      (old i) (newer i) (b₀ i) (v i) (l i) (x i))
      (fun i => report solver (r₀ i) (p₀ i) (t₀ i) (cap₀ i)
        (old i) (newer i) (b₀ i) (v i) (l i) (x i)) U Q := by
  let a₀ := fun i => Pencil.passes (start (b₀ i) 0) (t₀ i) (t₀ i)
  let s := fun i => lowerBatch (p₀ i) (cap₀ i) (old i) (newer i) (b₀ i) (v i) (x i) (a₀ i)
  let y := fun i => rootsOf (r₀ i) (p₀ i) (b₀ i) (v i) (l i)
  have k : ∀ i, Raise.Allowed (s i) := fun i =>
    lower_allowed (e i).checked.first (e i).checked.lower
  have p := (paid_routing e h).paced Q
  have r := p.seq (paced_restoration (a:=s) (α:=a₀) (solver:=solver)
    (fun i => (e i).checked.first) (fun i => (e i).checked.lower)
    k (fun i => (e i).mid) h v₀ d₀ u g y)
  exact r.thenPaid (paid_pressed h (fun i => (e i).checked.reader) (fun i => (e i).last))

end

end

/-! Collect the dimension inequalities needed on both sides of a cut. -/
section
open Branched.Rescan
variable {F : Type} [Field F] [DecidableEq F] {n d p r u M N B E : ℕ}
  {z z₀ : Cabinet F} {x : Tableau F} {v : Addr} {l : Answer}
  {b : Depot F} {s : Raise.Batch F} {out : Raise.Done F} {a₀ : Pencil F}
  {y : Cabinet F × Tableau F} {old newer : Mem Bool}
  {solver : Sparse.Input F → Sparse.Stage F}

structure Allowance (u M n d : ℕ) : Prop where
  high : 14*d+5 ≤ u^12
  wide : 2*(n+7*d+3) ≤ M
  tall : u^12 ≤ M
  many : 165 ≤ M
  span : 13*(n+1) ≤ M

theorem allowance {a : Settings} {s : Rescan.State F} (h : Rescan.Room a s N)
    (l : N ≤ M) (b : 165 ≤ M) : Allowance a.2.1.1 M (Rescan.width s) (Rescan.height s) :=
  ⟨h.row,h.page.trans l,h.scale.trans l,b,h.span.trans l⟩

theorem Allowance.live (v : Allowance u M n d) : 0 < u := by
  have h := v.high
  exact Nat.pos_of_ne_zero (by intro e;rw [e] at h;simp at h)

theorem Allowance.power (v : Allowance u M n d) : u^2 ≤ u^12 :=
  Nat.pow_le_pow_right v.live (by decide)

theorem Allowance.space (v : Allowance u M n d) (h : logFactor B ≤ 8*logFactor M) :
    Rounds.ArchiveSpace (u^12) M n d (10*n) B := by
  refine ⟨v.high,v.wide,v.tall,v.many,?_,h⟩
  have m := v.span
  exact (by omega : 10*n ≤ 165*M).trans (Nat.le_mul_of_pos_right _ (logFactor_pos M))

theorem Allowance.zero (v : Allowance u M n d) :
    Rounds.ArchiveSpace (u^12) M n d (10*n) 0 :=
  v.space ((logFactor_mono (Nat.zero_le M)).trans (Nat.le_mul_of_pos_left _ (by decide)))

/-! Charge both postorder reads to the same rectangular page bound. -/
theorem Allowance.rate (v : Allowance u M n d) (E : ℕ) :
    (M:ℝ) ≤ Feed.amountDue E u M :=
  (v.zero.short Feed.twelfth).trans (Feed.page_bound E _ _)

theorem Allowance.small (v : Allowance u M n d) {c : ℝ} (h : c ≤ 41020) (E : ℕ) :
    c * Feed.amountDue E u M ≤ Feed.ceiling E u M :=
  mul_le_mul_of_nonneg_right h ((Nat.cast_nonneg _).trans (v.rate E))

theorem Allowance.page (v : Allowance u M n d) {c : ℝ} (h : 0 ≤ c) (k : c ≤ 41020)
    (E : ℕ) : c * Feed.unitPage u M ≤ Feed.ceiling E u M :=
  (mul_le_mul_of_nonneg_left (Feed.page_bound E _ _) h).trans (v.small k E)

theorem Allowance.le (v : Allowance u M n d) (E : ℕ) : (M:ℝ) ≤ Feed.ceiling E u M :=
  (v.zero.short Feed.twelfth).trans
    ((one_mul _).symm.le.trans (v.page zero_le_one (by norm_num) E))

theorem ReadBill.mono {δ t w : ℝ} (g : ReadBill δ n z x t) (h : t ≤ w) :
    ReadBill δ n z x w := ⟨g.load.trans h,g.entry.trans h⟩

theorem Allowance.read [NeZero n] (v : Allowance u M n d)
    (a : ReadShape n d z x) (g : ReaderReady n z (prior n z x).1 (prior n z x).2)
    (h : logFactor (Roll.depth (Roll.layer z)) ≤ 8*logFactor M)
    (k : tickets (deposit z) ≤ 165*u^12*M*logFactor M) (E : ℕ) :
    ReadBill (1/12) n z x (Feed.ceiling E u M) :=
  (a.bill g (v.space h) k Feed.twelfth).mono (v.page (by norm_num) (by norm_num) E)

/-! Control the unchanged tape and rebuilt lower matrix. -/
theorem Allowance.tape [NeZero n] (v : Allowance u M n d)
    (a : ReadShape n d z x) (g : ReaderReady n z (prior n z x).1 (prior n z x).2) (E : ℕ) :
    mapPrice n z x ≤ Feed.ceiling E u M := by
  let y := pressed n z x
  have c : (Observed.layout n y.2.1).count ≤ 10*n := g.count
  have w : y.2.2.1.1 ≤ 4*(Bands.rowSet n x.1.2.1).card+2 := g.valid.result.2
  rw [a.rows] at w
  exact (Restart.translate_mono (n:=n) le_rfl c (by omega : y.2.2.1.1 ≤ 6*d+2)).trans
    ((v.zero.translated Feed.twelfth).trans (v.page (by norm_num) (by norm_num) E))

theorem Allowance.form (v : Allowance u M n d)
    (c : out.2.1.1 ≤ 10*n) (w : out.2.2.1.1 ≤ 6*d) (E : ℕ) :
    FormRate (1/12) n d out (Feed.ceiling E u M) :=
  (Feed.reconstruct_le (X:=clip n d out.1 out.2.1) (D:=out.2.2.1)
    v.zero le_rfl le_rfl c (w.trans (Nat.le_add_right _ 2))).trans
      (v.page (by norm_num) (by norm_num) E)

theorem Allowance.height (v : Allowance u M n d) (w : out.2.2.1.1 ≤ 6*d) :
    logFactor out.2.2.1.1 ≤ 8*logFactor M := by
  have b := v.wide
  exact (logFactor_mono (by omega : out.2.2.1.1 ≤ M)).trans (Nat.le_mul_of_pos_left _ (by decide))

/-! Bound the number of comparison rounds by the square of the scale. -/
theorem Allowance.raw (v : Allowance u M n d) {c : ℝ} (h : 0 ≤ c) (k : c ≤ 41020)
    (E : ℕ) : c*((u:ℝ)^16*M) ≤ Feed.ceiling E u M := by
  have t : (u:ℝ)^16*M ≤ Feed.basic u M :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ (Nat.one_le_cast.mpr (logFactor_pos _)))
  exact (mul_le_mul_of_nonneg_left (t.trans (Feed.basic_le E _ _)) h).trans (v.small k E)

theorem Allowance.sizes (v : Allowance u M n d) :
    ((n:ℝ)+1 ≤ M) ∧ ((d:ℝ)+1 ≤ (u:ℝ)^12) ∧ ((↑(6*d+2:ℕ):ℝ)+1 ≤ (u:ℝ)^12) := by
  have t := v.high
  have w := v.span
  exact ⟨by exact_mod_cast (by omega : n+1 ≤ M),
    by exact_mod_cast (by omega : d+1 ≤ u^12),
    by exact_mod_cast (by omega : 6*d+2+1 ≤ u^12)⟩

theorem Allowance.turn (v : Allowance u M n d) :
    ((↑(8*u^2:ℕ):ℝ)+1 ≤ 9*(u:ℝ)^2) ∧ ((↑(2*(8*u^2):ℕ):ℝ)+1 ≤ 17*(u:ℝ)^2) ∧
    ((↑(2*(8*u^2)+1:ℕ):ℝ)+1 ≤ 18*(u:ℝ)^2) := by
  push_cast
  have p : 1 ≤ (u:ℝ)^2 := one_le_pow₀ (Nat.one_le_cast.mpr v.live)
  constructor
  · linarith only [p]
  constructor <;> linarith only [p]

/-! Control the sparse descent and all lower basis crossings. -/
theorem Allowance.descent (v : Allowance u M n d) (E : ℕ) :
    Pencil.passCost n (8*u^2) ≤ Feed.ceiling E u M := by
  obtain ⟨h,_,w⟩ := v.turn
  have e := v.sizes.1
  unfold Pencil.passCost Pencil.turnCost
  calc
    _ ≤ 9*(u:ℝ)^2 * (18*(u:ℝ)^2*M) := by gcongr
    _ = 162 * ((u:ℝ)^4*M) := by ring
    _ ≤ 162 * ((u:ℝ)^16*M) := by
      have j : 1 ≤ (u:ℝ) := Nat.one_le_cast.mpr v.live
      gcongr
      norm_num
    _ ≤ _ := v.raw (by norm_num) (by norm_num) E

theorem Allowance.migrate (v : Allowance u M n d) (E : ℕ) :
    migration n (2*(8*u^2)) d ≤ Feed.ceiling E u M := by
  have w := v.turn.2.1
  obtain ⟨h,_,k⟩ := v.sizes
  unfold migration Transit.bill Pencil.turnCost
  calc
    _ ≤ (u:ℝ)^12 * (17*(u:ℝ)^2*M) := by gcongr
    _ = 17 * ((u:ℝ)^14*M) := by ring
    _ ≤ 17 * ((u:ℝ)^16*M) := by
      have j : 1 ≤ (u:ℝ) := Nat.one_le_cast.mpr v.live
      gcongr
      norm_num
    _ ≤ _ := v.raw (by norm_num) (by norm_num) E

/-! Pay for simultaneous price restoration in both orientations. -/
theorem Allowance.climb (v : Allowance u M n d) (E : ℕ) :
    climbCost n d (8*u^2) ≤ Feed.ceiling E u M := by
  obtain ⟨h,w,_⟩ := v.turn
  obtain ⟨e,k,_⟩ := v.sizes
  have t : (↑(2*(8*u^2):ℕ):ℝ)+1 ≤ 17*(u:ℝ)^12 :=
    w.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast v.power) (by norm_num))
  unfold climbCost
  calc
    _ ≤ 17*(u:ℝ)^2*(9*(u:ℝ)^2*((M:ℝ)*(u:ℝ)^12 + M*(17*(u:ℝ)^12))) := by gcongr
    _ = 2754 * ((u:ℝ)^16*M) := by ring
    _ ≤ _ := v.raw (by norm_num) (by norm_num) E

/-! Control the lower observed search even when the row cap quadruples. -/
theorem weight_bound  (v : 0 < u) (f : 13*(n+1) ≤ N) (E : ℕ) :
    ((n:ℝ)+1)*Forest.Review.weight E n (4*u^4+2) ≤ 1372*Feed.amountDue E u N := by
  have p : 1 ≤ (u:ℝ) := Nat.one_le_cast.mpr v
  have t : ((↑(4*u^4+2:ℕ):ℝ)+1)^3 ≤ 343*(u:ℝ)^16 := by
    have y : (↑(4*u^4+2:ℕ):ℝ)+1 ≤ 7*(u:ℝ)^4 := by
      push_cast
      linarith only [one_le_pow₀ (n:=4) p]
    exact (pow_le_pow_left₀ (by positivity) y 3).trans
      (le_trans (le_of_eq (by ring : (7*(u:ℝ)^4)^3 = 343*(u:ℝ)^12))
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p (by decide)) (by norm_num)))

  have a : (n:ℝ)+1 ≤ N := by exact_mod_cast (by omega : n+1 ≤ N)
  have y : (logFactor n:ℝ)+1 ≤ 2*logFactor N := by
    have h := logFactor_mono (show n ≤ N by omega)
    have l := logFactor_pos N
    exact_mod_cast (by omega : logFactor n+1 ≤ 2*logFactor N)
  have l : (logFactor (Observed.allot n):ℝ) ≤ 8*logFactor N := by exact_mod_cast Feed.log_le f
  unfold Forest.Review.weight
  refine le_trans (b:=(N:ℝ)*(343*(u:ℝ)^16*(2*logFactor N:ℝ)^2*(8*logFactor N:ℝ)^E))
    (by gcongr) ?_
  unfold Feed.amountDue Feed.basic
  exact le_of_eq (by ring)

/-! Bound the certified lower search by the common price. -/
theorem Allowance.factor (w : Allowance u M n d) (E : ℕ) :
    ((n:ℝ)+1)*((d:ℝ)+1) ≤ Feed.amountDue E u M := by
  obtain ⟨h,k,_⟩ := w.sizes
  have t : (d:ℝ)+1 ≤ (u:ℝ)^16 :=
    k.trans (pow_le_pow_right₀ (Nat.one_le_cast.mpr w.live) (by decide))
  rw [mul_comm]
  refine le_trans ?_ (Feed.basic_le E _ _)
  exact (mul_le_mul t h (by positivity) (by positivity)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (Nat.one_le_cast.mpr (logFactor_pos _))))

theorem Allowance.price (w : Allowance u M n d) (h : p ≤ M) (E : ℕ) :
    Review.cost E n d (4*u^4+2) + (p:ℝ) ≤ Feed.ceiling E u M := by
  have a := w.factor E
  have b := weight_bound w.live w.span E
  have c := (Nat.cast_le.mpr h).trans (w.rate E)
  refine le_trans ?_ (w.small (c:=2965) (by norm_num) E)
  change 220*((n:ℝ)+1)*((d:ℝ)+1) +
    2*((n:ℝ)+1)*Forest.Review.weight E n (4*u^4+2) + p ≤ _
  linarith only [a,b,c]

/-! Bound all records encountered on the way down. -/
theorem Allowance.entry [NeZero n] {T : ℕ}
    (w : Allowance u M n d) (h : Certified n d T z x a₀ s out y)
    (a : (Repair.printed z).1.1 = n) (g : runsReady (deposit z))
    (c : tickets (deposit z) ≤ 152*M*logFactor M)
    (k : logFactor (Roll.depth (Roll.layer z)) ≤ 8*logFactor M) (E : ℕ) :
    ReadBill (1/12) n a₀.cabinet x (Feed.ceiling E u M) := by
  have t := h.lower.reader
  have f := h.books.depth_total a t.width
  have m := h.books.tickets h.entry h.cut a t.width g t.ready
  refine w.read h.first t ((logFactor_mono f).trans k) (m.trans (c.trans ?_)) E
  have r := w.high
  gcongr
  omega

/-! Bound records recreated by the upward pass. -/
theorem Allowance.exit [NeZero n] (w : Allowance u M n d)
    (h : Certified n d (8*u^2) z x a₀ s out y) (E : ℕ) :
    ReadBill (1/12) n y.1 y.2 (Feed.ceiling E u M) := by
  have t := h.reader
  have m := h.output.ticket_cost t.width t.ready w.span w.tall w.live
  have e := w.power.trans w.tall
  refine w.read h.second t (h.output.depth_cost t.width w.span (by omega)) (m.trans ?_) E
  have r := w.power
  gcongr
  norm_num

/-! Combine costs before, during and after the lower call. -/
theorem Allowance.invoice [NeZero n] (w : Allowance u M n d) (P : p ≤ M) (R : r ≤ M)
    (h : Certified n d (8*u^2) z x a₀
      (batch n d p (4*u^4+2) v old newer a₀.cabinet x) out y)
    (a : (Repair.printed z).1.1 = n) (g : runsReady (deposit z))
    (c : tickets (deposit z) ≤ 152*M*logFactor M)
    (k : logFactor (Roll.depth (Roll.layer z)) ≤ 8*logFactor M) (E : ℕ) :
    Invoice (1/12) E r p n d (8*u^2) z x a₀
      (batch n d p (4*u^4+2) v old newer a₀.cabinet x) out y
      (Feed.ceiling E u M) (8*logFactor M) := by
  refine ⟨h,(Nat.cast_le.mpr R).trans (w.le E),(Nat.cast_le.mpr P).trans (w.le E),
    w.descent E,?_,w.exit h E⟩
  exact ⟨w.entry h a g c k E,w.tape h.first h.lower.reader E,w.price P E,
    Feed.log_le w.span,w.migrate E,w.form h.lower.count h.lower.pages E,
    w.height h.lower.pages,w.climb E⟩

/-! Recover all payment obligations from the original archived input. -/
theorem quote [NeZero b.1.1.1.1.1] (w : Allowance u M b.1.1.1.1.1 b.1.1.1.1.2)
    (P : p ≤ M) (R : r ≤ M)
    (h : checkbook solver r p (8*u^2) (4*u^4+2) old newer b v l x)
    (g : runsReady b) (c : tickets b ≤ 152*M*logFactor M)
    (k : logFactor (Roll.depth (unroll b)) ≤ 8*logFactor M) (E : ℕ) :
    Bill solver (1/12) E r p (8*u^2) (4*u^4+2) old newer b v l x
      (Feed.ceiling E u M) (8*logFactor M) :=
  w.invoice P R h rfl g c k E

end

end NR53.Repair.Actual.Middle
