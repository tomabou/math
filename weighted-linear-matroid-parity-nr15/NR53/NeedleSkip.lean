import NR53.UncutTotals
import NR53.NeedleOut
import NR53.SparseMeterFull
import NR53.UncutBoardStep

/-! Count precisely the two kinds of scalar update. Skipping a zero multiplier leaves the corresponding command idle. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {o : H → Prop} {t : ℕ}
variable [Fintype U] {E : R.Resolution}
variable [DecidableEq F] {z : Cabinet F} {f : Grid F} {b₀ m : ℕ}
namespace Uncut
open Front.Look
variable {v₀ : Held.Frame F} {b₁ : Pocket F} {w : Look R z P}
  {X : Type} {j₀ : ℕ}
open Held.Online Held.Online.Sweep
variable {d e : Held.Offset F} {α : Fin n → Fin n} {g₀ : Fin n → F}
  {v₁ : Held.Frame F} {r₀ : Tops F} {t₀ : ℕ}
open Held.Online.Flex
variable {p₀ u₀ : Mem ℕ} {g₁ : Mem Bool}
open Bands
variable {β : Fin n → Fin n} {slot : Mem ℕ}
open Held.Online.Flex.Mass

section
open Windows.Pending (span)
variable {J : Issuer F} {Q S : Tape F} {l k₀ fee : ℕ}
variable {a₀ : Batch R z P} {q : Held.Online.Command F} {b o₀ : Bool}

def singleChange (q : Held.Online.Command F) := Held.Online.tag q = 2 ∨ Held.Online.tag q = 3

theorem single_tag (j : ℕ) (b : Bool) (a : ℕ × F) (v : Bool) :
    singleChange (Held.Online.Flex.choose t b j a v) ↔ a.2 ≠ 0 := by
  cases v <;> by_cases h : a.2 = 0 <;>
    simp [singleChange,Held.Online.Flex.choose,instr,h,localWord,plain,idleAt,Held.Online.tag,Held.Online.Sweep.word]

theorem line_count (b : Bool) (y : Directions m α g₀ d) :
    Held.Online.Flex.hits (Held.Online.Flex.single t b d g₁) (n+1) singleChange =
      #(univ.filter (fun i => g₀ i ≠ 0)) := by
  rw [Held.Online.Flex.hits,sum_range_succ',card_filter,← Fin.sum_univ_eq_sum_range]
  have z : ¬singleChange (Held.Online.Flex.single t b d g₁ 0) := by
    rw [Held.Online.Flex.single,single_tag,y.start]; simp
  rw [ite_eq_right z,add_zero]
  apply sum_congr rfl
  intro i _
  apply if_congr _ rfl rfl
  rw [Held.Online.Flex.single,single_tag,y.entry i,pointer]

theorem two_count (h : m ≤ n) (y : Directions m α g₀ d) :
    Held.Online.Flex.hits (two t (m+1) d g₁) (m+1+(n+1)) singleChange ≤
      2 * #(univ.filter (fun i => g₀ i ≠ 0)) := by
  have z : Held.Online.Flex.hits (Held.Online.Flex.single t true d g₁) (m+1) singleChange ≤
      Held.Online.Flex.hits (Held.Online.Flex.single t true d g₁) (n+1) singleChange :=
    sum_le_sum_of_subset (range_mono (Nat.succ_le_succ h))
  rw [two,hits_join,two_mul]
  exact Nat.add_le_add (z.trans_eq (line_count _ y)) (line_count _ y).le

theorem section_count (n m : ℕ) (p u : Mem ℕ) :
    Held.Online.Flex.hits (sectionTape F t o₀ n m p u) (n+n) singleChange = 0 := by
  have a (b) : Held.Online.Flex.hits (series F t b o₀ n m p u) n singleChange = 0 := by
    apply idle_hits
    intro i _
    unfold Held.Online.Flex.series Held.Online.Flex.action
    split
    · unfold wholePart
      split <;> simp [singleChange,Held.Online.Flex.send,Held.Online.tag,Held.Online.Sweep.word,idleAt,plain]
    split
    · unfold free
      split_ifs <;> simp [singleChange,releasePair,Held.Online.tag,Held.Online.Sweep.word,idleAt,plain]
    simp [singleChange,idleAt,Held.Online.tag,plain,Held.Online.Sweep.word]
  rw [sectionTape,hits_join,a,a,add_zero]

/-! Relate the two scalar command regions of the actual issued batch to the two sets charged in the history. -/
theorem event_count (w : Look R z P) (h : Denotes z n b₁) (v : Held.Frame F)
    (r : ∀ i : Fin n, r₀ i.val = topValues z i.val) :
    Held.Online.Flex.hits (traceTape t z v b₁ r₀) (spanOf (control z v b₁)) singleChange ≤
      2 * w.injected.card + 2 * w.ejected.card := by
  rw [traceTape,eventTape,spanOf,show (backInput z v b₁ r₀).1 = control z v b₁ by rfl,hits_join]
  apply Nat.add_le_add
  · rw [requestTape,leading,hits_join,beforePart,cutSize,section_count,zero_add,
      inwardSteps,(local_eq h v).1,stops_eq h]
    have y : #(univ.filter (fun i => closing w i ≠ 0)) = w.injected.card := by
      simp [closing,injected]
    rw [← y]
    exact two_count w.state.root.data.bound (enter_correct w h v)
  · rw [resumeTape,show (backInput z v b₁ r₀).1 = control z v b₁ by rfl,
      trailing,hits_join,afterPart,cutSize,section_count,add_zero,outwardSteps,
      show (backInput z v b₁ r₀).1 = control z v b₁ by rfl,(local_eq h v).1,stops_eq h]
    exact two_count w.state.root.data.bound (leave_correct w h v r)

theorem Batch.scalar_count (e : Batch R z P) :
    Held.Online.Flex.hits (e.tape J t) e.size singleChange ≤
      2*e.seen.injected.card + 2*e.seen.ejected.card := by
  have q := J.agrees t z e.source e.pocket e.head
  refine le_trans (le_of_eq ?_) (event_count (t:=t) e.seen e.cut e.source e.known)
  exact sum_congr rfl (fun i h => by rw [tape,q.eq (mem_range.mp h)])

/-! Amortize the instruction count against gauge growth and the starting supply of nonzero coefficients. -/
theorem Chain.charge (d : Chain J R z P t Q l k₀ fee) (b : ℕ)
    (base : b ≤ n*(16*z.1.1.1.1.1.2+17))
    (next : ∀ w : Look R z P, b+w.injected.card ≤ n+w.totalAt) :
    Held.Online.Flex.hits Q l singleChange + 4*b ≤
      2*inkCount n z + 4*(n*(16*z.1.1.1.1.1.2+17)) := by
  induction d generalizing b with
  | done =>
    simp only [Held.Online.Flex.hits,range_zero,sum_empty,zero_add]
    omega
  | @step _ _ _ _ _ z _ t Q l k fee e _ ih =>
    have u := e.seen.total_bound
    have g : n+e.seen.totalAt ≤ n*(16*z.1.1.1.1.1.2+17) :=
      (Nat.add_le_add_left u _).trans_eq (by ring)
    have y := ih (n+e.seen.totalAt) g (fun v => by
      have m := e.seen.pay_injected v e.order
      omega)
    have s := e.seen.stock_balance
    have a := e.scalar_count (J:=J) (t:=t)
    have r := next e.seen
    rw [hits_join]
    change Held.Online.Flex.hits Q l singleChange + 4*(n+e.seen.totalAt) ≤
      2*inkCount n (hopBack z) + 4*(n*(16*z.1.1.1.1.1.2+17)) at y
    omega

theorem Chain.scalar_count (d : Chain J R z P t Q l k₀ fee) :
    Held.Online.Flex.hits Q l singleChange ≤
      2*inkCount n z + 4*(n*(16*z.1.1.1.1.1.2+17)) := by
  simpa only [mul_zero,add_zero] using d.charge 0 (Nat.zero_le _) (fun w =>
    (Nat.zero_add _).le.trans (w.injected_le.trans (Nat.le_add_right _ _)))

/-! Bound the total number of non-idle instructions on a complete execution by counting bulk, local and scalar instructions separately. -/
def liveSet (Q : Tape F) (l : ℕ) := (range l).filter fun i => Held.Online.tag (Q i) < 4

theorem live_size (Q : Tape F) (l : ℕ) :
    (liveSet Q l).card ≤ bulks Q l + localCount Q l true + localCount Q l false +
      Held.Online.Flex.hits Q l singleChange := by
  simp only [liveSet,card_filter,bulks,localCount,Held.Online.Flex.hits,singleChange,
    ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have e := Bool.eq_false_or_eq_true (dir (Q i))
  split_ifs <;> grind

theorem Chain.active_count (d : Chain J R z P t Q l k₀ fee) :
    (liveSet Q l).card ≤ 2*inkCount n z + 100*((z.1.1.1.1.1.2+1)*(n+1)) := by
  apply (live_size Q l).trans
  obtain ⟨a,b⟩ := d.transfers
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a (b true)) (b false))
    d.scalar_count).trans ?_
  simp only [span,Windows.Pending.axis,ite_true,Bool.false_eq_true,ite_false]
  ring_nf
  omega

end

/-! Keep the non-idle cardinality certificate for exactly the constructed tape. A local bound on each stack suffices for the selective meter. -/
section
open Stages
open Windows.Pending (span)
variable {J : Issuer F} {Q S : Tape F} {l k₀ fee : ℕ}
variable {a₀ : Batch R z P} {i₀ i₁ : ℕ} {q q' : Command F} {g : Mem Bool}
variable {K₀ N₀ T₀ s₀ : ℕ}
open Alarm.Pilot (fetch message)
variable {δ : ℝ}
namespace Timeline
open Alarm
variable {p₁ : Alarm.Relay.Scan F} {c₀ : ℕ}

section
open Track (heads)
variable {a₃ : Track F}

def Track.liveCells (a : Track F) := liveSet a.tape (a.pos a.stops)

structure Selected (J : Issuer F) (a : Track F) : Prop extends Counted J a where
  cells : a.liveCells.card ≤ 2*inkCount a.wide a.start + 100*((a.top+1)*(a.wide+1))

def Track.Sparse (a : Track F) (t : ℕ) := ∀ i : Fin a.wide, Pile.inked (piles a.wide a.start i) ≤ t

theorem Selected.live_bound (v : Selected J a₃) (u : a₃.high ≤ t) (e : a₃.Sparse t) :
    a₃.liveCells.card ≤ 7*t*a₃.cols := by
  have i : inkCount a₃.wide a₃.start ≤ t*a₃.cols := by
    apply (sum_le_sum (s:=univ) (fun i _ => e i)).trans
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_of_succ_le v.fit.cols)
  have a := Nat.mul_le_mul (v.fit.rows.trans u) v.fit.cols
  apply v.cells.trans
  rw [mul_assoc 7]
  rw [mul_assoc 20] at a
  omega

end

/-! Each change of the pending epoch is charged once. Commands outside the resulting selection leave both the frame and its counters unchanged. -/
namespace Track
variable {a₃ : Track F}
variable {g₃ : Device F}
variable {I : Type*} {A₃ : I → Track F} {j₃ k₃ : I → ℕ} {q₃ : I → Tape F} {T : I → ℝ}

def tickAt (a : Track F) (j : ℕ) := Held.Online.prior (fetch F) a.history j

def boundaries (a : Track F) (l : ℕ) :=
  (Finset.range l).filter fun j => a.tickAt j ≠ a.tickAt (j+1)

def required (a : Track F) := a.liveCells ∪ a.boundaries (a.pos a.stops)

theorem tick_next (a : Track F) (j : ℕ) :
    a.tickAt (j+1) = Windows.Pending.stamp a.window (marker (metered a.tape j)) :=
  (Pilot.next_stamp (x:=a.history) (i:=j)).symm

theorem tick_growth (v : a₃.Sound) (u : i₀ < a₃.pos a₃.stops) :
    a₃.tickAt i₀ ≤ a₃.tickAt (i₀+1) := by
  cases i₀ with
  | zero => exact Nat.zero_le _
  | succ i =>
    have b := v.valid.schedule.rising i (Nat.le_of_succ_le u) (i+1) u (Nat.le_succ _)
    rw [tick_next,tick_next]
    apply Nat.div_le_div_right
    apply Nat.sub_le_sub_right
    unfold actions at b
    rw [message,message] at b
    exact b

theorem boundary_count (v : a₃.Sound) (u : l ≤ a₃.pos a₃.stops) :
    (a₃.boundaries l).card ≤ a₃.tickAt l := by
  induction l with
  | zero => simp [boundaries]
  | succ l ih =>
    have r := ih (Nat.le_of_succ_le u)
    have p := tick_growth v u
    simp only [boundaries,card_filter] at r ⊢
    rw [sum_range_succ]
    split <;> omega

theorem tick_cap (a : Track F) (l : ℕ) : a.tickAt l ≤ bulks a.tape l := by
  cases l with
  | zero => exact Nat.zero_le _
  | succ l =>
    rw [tick_next]
    change (min (time (a.tape l)) (bulks a.tape l)-1)/a.window ≤ _
    exact (Nat.div_le_self _ _).trans ((Nat.sub_le _ _).trans
      ((min_le_right _ _).trans (count_mono a.tape (Nat.le_succ _))))

theorem required_range (a : Track F) : a.required ⊆ Finset.range (a.pos a.stops) :=
  union_subset (filter_subset _ _) (filter_subset _ _)

/-! Omitting an instruction is justified by equality of the complete online machine state. Epoch changes are retained in the time sum. -/
theorem skip_desk (a : Track F) (h : i₀ < a.pos a.stops) (z : i₀ ∉ a.required) :
    a.desk (i₀+1) = a.desk i₀ := by
  have m : ¬ Held.Online.tag (a.tape i₀) < 4 :=
    fun e => z (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr h,e⟩))
  have p : a.tickAt i₀ = a.tickAt (i₀+1) :=
    of_not_not fun e => z (mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr h,e⟩))
  refine Prod.ext (Prod.ext ?_ p.symm) ?_
  · change bulks a.tape (i₀+1) = _
    rw [count_next,afterCount,ite_eq_right (by omega)]
    rfl
  rw [tick_next] at p
  change (issue (a.panel i₀) a.window (a.tickAt i₀)
    (Held.Online.request (fetch F) a.history i₀)).2 = a.panel i₀
  rw [message]
  change update (refresh (a.panel i₀) a.window (a.tickAt i₀)
    (metered a.tape i₀)) (metered a.tape i₀) = a.panel i₀
  have d : Held.Online.tag (metered a.tape i₀) = Held.Online.tag (a.tape i₀) := rfl
  rw [refresh,Windows.Pending.before,Windows.Pending.same,ite_eq_left (decide_eq_true p)]
  simp only [update,d,decide_eq_true_eq]
  split_ifs <;> first | rfl | omega

theorem required_count (v : Selected J a₃) (u : a₃.high ≤ t) (e : a₃.Sparse t) :
    a₃.required.card ≤ 8*t*a₃.cols := by
  have h := (boundary_count v.toSound le_rfl).trans
    ((tick_cap a₃ _).trans (v.mass.trans v.fit.rows))
  have b := h.trans (u.trans (Nat.le_mul_of_pos_right t (by have := v.fit.cols;omega : 0 < a₃.cols)))
  have r := Nat.add_le_add (v.live_bound u e) b
  exact (card_union_le _ _).trans (r.trans_eq (by ring))

theorem required_meter (v : Selected J a₃) (h : 0 ≤ δ) (u : a₃.high ≤ t) (e : a₃.Sparse t) :
    (∑ i ∈ a₃.required, a₃.cell δ i) + Held.Online.terminal δ (fetch F) a₃.history 1 ≤
      meterFee δ a₃.high a₃.cols a₃.window t :=
  v.toCounted.sample h u (required_count v u e) a₃.required_range

end Track

end Timeline
end

end Uncut

end NR53.Phys
