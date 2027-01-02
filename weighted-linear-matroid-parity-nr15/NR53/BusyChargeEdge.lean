import NR53.LadderTestBudget
import NR53.StableRankDebit
import NR53.WaitMarksLimit
import NR53.BusyRankStart

/-! Charge all logically possible test rows, not just those observed by one selected implementation. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look
open Finset Reserve Alarm
variable {F X Y Z : Type} [Field F] [DecidableEq F] {n m i j : ℕ}
open Skew Skew.Hubs Wedge
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
variable (w : Look R x P) {ρ : Fin n → ℕ} {z : Carried F} {base : Mem ℕ}
  {ds : List Alarm.Record} {d : Alarm.Record}
open Stages Phys Phys.Bands Activity Pilot
open Scope
variable {r : ℕ} {v : Held.Frame F}
variable {v' : Held.Frame F} {s : Pocket F} {i₀ k t : ℕ} {e : Engine F}
variable {a : Film F}
variable {c : Device F} {s' : Pocket F} {z' : Carried F}
open EchoCheck Skew.Hubs.Delayed
variable {q : Reel F} {π : Plan} (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Classical
variable {ρ' : Fin n → ℕ} {A : Posted F (Fin n)} {l : ℕ}
variable {u v₀ : Delayed.Desk F w.peel.Tops (Fin n)}
  {Z₀ : Fin n → Finset w.peel.Free} {i₁ : Fin n} {b : ℕ}
variable {β : ℕ} {s₁ : Reserve.Station F} {Q : Reserve.Index} {j₁ : Fin n}
open Matrix Wedge.Ladder
variable {L : Set (Fin n)} {V : w.afterHubs.Resolution} {N : ℕ}
  {f : Cursor F} {Y : Mem Bool}
open Skew.Hubs.EndTime
variable {old pins names : Mem ℕ} {k₁ : Fin n}
variable {B T : ℕ} {p₀ p₁ : Mem ℕ} {u₀ u₁ : Delayed.Desk F w.peel.Tops (Fin n)}
variable {i₂ : Fin n} {v₁ v₂ : Delayed.Desk F w.peel.Tops (Fin n)}
  {k₂ r₂ t₂ : ℕ}

section
variable {Q₁ : Reserve.Index} {b₁ b₂ : ℕ}

def busyRows (ρ : Fin n → ℕ) (Z : Fin n → Finset w.peel.Free)
    (v : Delayed.Desk F w.peel.Tops (Fin n)) :=
  univ.filter fun i => ∃ j, w.tested ρ Z v i j

def busyCost (ρ : Fin n → ℕ) (Z : Fin n → Finset w.peel.Free)
    (v : Delayed.Desk F w.peel.Tops (Fin n)) :=
  ∑ i, #(univ.filter (w.tested ρ Z v i))

theorem busy_rows : #(w.busyRows ρ Z₀ v₀) ≤ w.busyCost ρ Z₀ v₀ := by
  rw [busyRows,card_filter]
  unfold busyCost
  apply sum_le_sum
  intro i _
  split
  next h =>
    obtain ⟨j,p⟩ := h
    exact card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,p⟩⟩
  exact Nat.zero_le _

theorem busy_budget (g : Ranked w.guide ρ) (m : w.Timetable ρ Z₀)
    (f : Function.Injective ρ) (whole : w.Entire ρ Z₀ n u v₀ b t) :
    w.busyCost ρ Z₀ v₀ + y.testFund (w.nextOrder y v₀) ≤ w.testFund ρ + 12*ratePairs n x := by
  have z := sum_le_sum (s:=univ) fun i _ => w.test_row g m y whole f i
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← Finset.mul_sum] at z
  have h : w.busyCost ρ Z₀ v₀ + y.heldCount (w.nextOrder y v₀) ≤
      w.heldCount ρ + 2*fanWork x.1.1.1.1.1.2 (univ.filter (w.detour y v₀.L)) := z
  have l := w.fan_detour y v₀.L
  have r := w.scan_payment g m y whole
  have u₀ : fanWork x.1.1.1.1.1.2 (univ.filter (w.expands y)) + y.coolCost =
      w.coolCost := w.hot_payment y univ
  unfold testFund
  omega

/-! A single potential pays for marked axes, lost ranks, and nonempty watch lists without a linear fee at every call. -/
def obstacles (ρ : Fin n → ℕ) (Z : Fin n → Finset w.peel.Free)
    (v : Delayed.Desk F w.peel.Tops (Fin n)) (Q : Reserve.Index) :=
  (w.attention Q ∪ (w.ranksIn \ w.retained y v.L)) ∪ w.busyRows ρ Z v

def gateFund (ρ : Fin n → ℕ) := w.dueSum + w.rankFund + w.testFund ρ

theorem obstacles_le :
    #(w.obstacles y ρ Z₀ v₀ Q) ≤
      #(w.attention Q) + w.rankEdits y v₀.L + w.busyCost ρ Z₀ v₀ := by
  refine (card_union_le ..).trans (Nat.add_le_add ((card_union_le ..).trans ?_) (w.busy_rows))
  unfold rankEdits
  dsimp only
  omega

end

/-! Previously sleeping axes have a different input part. The possible first activation cannot wake them. -/
theorem sleeping_wake
    (r : w.BeforePart ρ (ρ i₁) i₁)
    (p : w.parts.ofAxis i₂ = w.parts.ofAxis i₁)
    {t : ℕ} {z : Fin n → F} (side : Bool) :
    sleeping w.afterHubs (w.lateSet (w.eligible ρ Z₀ (ρ i₁)) side) u ⊆
    sleeping w.afterHubs (w.lateSet (w.eligible ρ Z₀ (ρ i₁)) side)
      (u.wakeAt w.afterHubs i₂ t z) := by
  intro j e
  obtain ⟨m,h,v⟩ := mem_filter.mp e
  have d : w.afterHubs.ofAxis j ≠ w.afterHubs.ofAxis i₂ := by
    intro y
    have a := (w.parent_of_child y).trans p
    exact r (a ▸ h.1.1)
  exact mem_filter.mpr ⟨m,h,by simpa only [Delayed.Desk.wakeAt,wake_away d] using v⟩

/-! In any legal scan that issues this unmarked primary, inspection of the waiting list is forced before any different operation. -/
theorem busy_prefix (g : Ranked w.guide ρ) (m : w.Timetable ρ Z₀)
    (f : Function.Injective ρ) (a : w.guide.active i₁) (c : ¬w.opening (w.parts.ofAxis i₁))
    (s : w.Stops ρ Z₀ (ρ i₁) u b)
    (z : ¬Heard w.afterData u.L u.order i₁)
    (h : Delayed.Chain w.afterHubs (w.eligible ρ Z₀ (ρ i₁+1)) w.fixedOld u v₀ t)
    (p : v₀.L.used i₁) :
    let A := w.eligible ρ Z₀ (ρ i₁)
    let B := w.eligible ρ Z₀ (ρ i₁+1)
    ∃ v k l, Delayed.Chain w.afterHubs B w.fixedOld u v k ∧
      Delayed.Chain w.afterHubs B w.fixedOld v v₀ l ∧ ¬u.L.used i₁ ∧ v.L.used i₁ ∧
      ∀ side, sleeping w.afterHubs (w.lateSet A side) u ⊆
        sleeping w.afterHubs (w.lateSet A side) v := by
  obtain ⟨V,_⟩ := visible_resolution w.afterHubs
  have r := (w.state_at g m V s).1
  have q := w.lift_cut g m r s.done
  have n₀ := w.cut_unused a r
  by_cases y : (u.M (w.afterHubs.ofAxis i₁)).live
  · have e := w.live_ready f c r s.done y
    obtain ⟨k,l,t₀⟩ := force_post (E:=V) ⟨q.frame,q.fresh⟩ e.1 e.2 z h n₀ p
    exact ⟨_,_,_,.step .nil k,t₀,n₀,.inl rfl,fun _ => Subset.rfl⟩
  rcases h.uncons with rfl|⟨v,k,l,e⟩
  · exact (n₀ p).elim
  obtain ⟨j,t₀,u₀,d,d₀,a₀,rfl⟩ := w.only_wake f c s.done y z l
  have b₀ := w.before_dead r.frame (w.cut_window m r s.done) c y
  obtain ⟨_,q₀,g₀⟩ := w.wake_ready f a c r s.done b₀ d d₀ a₀
  have v := q.follow l
  obtain ⟨k₀,l₀,t₁⟩ := force_post (E:=V) ⟨v.frame,v.fresh⟩ q₀ g₀ z e n₀ p
  exact ⟨_,_,_,.step (.step .nil l) k₀,t₁,n₀,.inl rfl,w.sleeping_wake b₀ d⟩

/-! Every previously allowed sleeping axis belongs to an opened part. A silent interval never wakes such a part. -/
theorem sleeping_open (g : Ranked w.guide ρ) (m : w.Timetable ρ Z₀)
    (s : w.Stops ρ Z₀ N u b) (e : j₁ ∈ w.eligible ρ Z₀ N)
    (z : ¬(u.M (w.afterHubs.ofAxis j₁)).live) :
    w.opening (w.parts.ofAxis j₁) := by
  obtain ⟨V,_⟩ := visible_resolution w.afterHubs
  have q := (w.state_at g m V s).1
  exact by_contra (fun c => w.before_dead q.frame (w.cut_window m q s.done) c z e.1)

theorem untouched_open (t : w.Passed ρ old pins N u names B v₀ p₀)
    (e : w.opening (w.parts.ofAxis j₁)) :
    v₀.M (w.afterHubs.ofAxis j₁) = u.M (w.afterHubs.ofAxis j₁) := by
  induction t with
  | init => rfl
  | gap _ _ ih => exact ih
  | one _ _ c a _ _ ih =>
    apply Eq.trans _ ih
    rcases a with ⟨_,rfl,_⟩|⟨_,_,j,t,z,p,_,_,rfl⟩
    · rfl
    have y : w.afterHubs.ofAxis j₁ ≠ w.afterHubs.ofAxis j :=
      fun g => c (((w.parent_of_child g).trans p) ▸ e)
    exact wake_away y

theorem sleeping_same (g : Ranked w.guide ρ) (m : w.Timetable ρ Z₀)
    (f : Function.Injective ρ) (s : w.Stops ρ Z₀ N u b)
    (t : w.Passed ρ old pins N u names B v₀ p₀) (side : Bool) :
    sleeping w.afterHubs (w.lateSet (w.eligible ρ Z₀ B) side) v₀ =
      sleeping w.afterHubs (w.lateSet (w.eligible ρ Z₀ N) side) u := by
  apply Subset.antisymm
  · induction t with
    | init => exact Subset.rfl
    | gap _ e ih => rw [w.hole_agree e];exact ih
    | one _ _ c y _ p ih =>
      exact Subset.trans (w.late_subset (Z₀:=Z₀) f c p y side) ih
  intro j e
  obtain ⟨d,⟨l,r⟩,z⟩ := mem_filter.mp e
  have O := w.sleeping_open g m s l z
  exact mem_filter.mpr ⟨d,⟨w.eligible_grow (w.span_le t) l,r⟩,by rwa [w.untouched_open t O]⟩

/-! A surviving unmarked old primary stopped for a nonempty watch list contributes a genuine test for every such waiter. -/
theorem busy_test (g : Ranked w.guide ρ) (m : w.Timetable ρ Z₀)
    (f : Function.Injective ρ) (a : w.guide.active i₁) (c : ¬w.opening (w.parts.ofAxis i₁))
    (s : w.Stops ρ Z₀ (ρ i₁) u b)
    (z : ¬Heard w.afterData u.L u.order i₁)
    (h : Delayed.Chain w.afterHubs (w.eligible ρ Z₀ (ρ i₁+1)) w.fixedOld u v₀ t)
    (p : v₀.L.used i₁) (q : Delayed.Chain w.afterHubs Set.univ w.fixedOld v₀ v₁ k)
    (l : ρ i₁ < n)
    (e : j₁ ∈ sleeping w.afterHubs (w.lateSet (w.eligible ρ Z₀ (ρ i₁)) (!w.dye i₁)) u) :
    w.tested ρ Z₀ v₁ i₁ j₁ := by
  obtain ⟨v,r,s₀,y,d,g₀,g₁,g₂⟩ := w.busy_prefix g m f a c s z h p
  refine ⟨ρ i₁,b,r,s₀+k,u,v,l.le,s,?_,(d.mono (Set.subset_univ _)).trans q,g₀,g₁,?_⟩
  · rw [nextSet,ite_eq_left l];exact y
  rw [nextSet,ite_eq_left l]
  obtain ⟨a,⟨b,c⟩,d⟩ := mem_filter.mp (g₂ _ e)
  exact mem_filter.mpr ⟨a,⟨w.eligible_grow (Nat.le_succ _) b,c⟩,d⟩

/-! A genuine nonterminal endpoint selected by the mark and waiting test must be in the amortized set. Only an extension of this very prefix may be used. -/
section
variable {Q₁ : Reserve.Index} {b₁ b₂ : ℕ}

theorem edge_charged (g : Ranked w.guide ρ) (m : w.Timetable ρ Z₀)
    (f : Function.Injective ρ) (whole : w.Entire ρ Z₀ n u₁ v₂ b₁ t₂)
    (e : Output π x d) (h : w.Frozen d Q v₀) (z : Reserve.More Q Q₁ k₂)
    (s : w.Stops ρ Z₀ N u b) (r : w.Passed ρ old pins N u names (ρ i₁) v₀ p₀)
    (p : w.Stops ρ Z₀ (ρ i₁) v₀ b₂)
    (q : Delayed.Chain w.afterHubs (w.eligible ρ Z₀ (ρ i₁+1)) w.fixedOld v₀ v₁ t)
    (v : v₁.Done w.afterHubs (w.eligible ρ Z₀ (ρ i₁+1)))
    (l : Delayed.Chain w.afterHubs Set.univ w.fixedOld v₁ v₂ k)
    (i : i₁ ∈ w.borders (w.eligible ρ Z₀ N) u Q) :
    i₁ ∈ w.obstacles y ρ Z₀ v₂ Q₁ := by
  obtain ⟨a,b₀⟩ := w.border_iff.mp i
  have x₀ : i₁ ∈ w.ranksIn := mem_filter.mpr ⟨mem_univ _,a⟩
  by_cases j : i₁ ∈ w.attention Q
  · exact mem_union_left _ (mem_union_left _ (w.attention_more z j))
  by_cases j₀ : i₁ ∈ w.retained y v₂.L
  swap
  · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨x₀,j₀⟩))
  have c : ¬w.opening (w.parts.ofAxis i₁) := fun l => j (mem_filter.mpr ⟨x₀,.inl l⟩)
  have d₀ : ¬0 < Reserve.degree Q (i₁.val+1) := fun l => j (mem_filter.mpr ⟨x₀,.inr l⟩)
  have a₀ := w.frozen_silent e h p a (Nat.eq_zero_of_not_pos d₀)
  have a₁ := w.by_rank g m y whole (mem_filter.mp j₀).2 a (Nat.lt_succ_self _)
    (p.next q v) l
  obtain ⟨j',a₂⟩ := card_pos.mp ((b₀.resolve_left c).resolve_left d₀)
  rw [← w.sleeping_same g m f s r] at a₂
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,_,w.busy_test g m f a c p a₀ q a₁ l
    (whole.last _ a) a₂⟩)

end

end NR53.Front.Look
