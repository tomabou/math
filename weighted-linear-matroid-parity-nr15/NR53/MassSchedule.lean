import NR53.MassDebit
import NR53.HeldGeometry
import NR53.SweepPilot

/-! The two families of transfers satisfy the support hypothesis of the pending update engine. All comparisons use real tape indices and membership predicates. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Held.Online.Flex.Mass
section
open Finset NR53.Held.Online.Sweep
open Windows.Pending (span)
variable {F X : Type} [Field F] [DecidableEq F]
  {n m k i j h r s t w l : ℕ} {B A : Grid F}
  {b o : Bool} {z y : Frame F} {v : F} {q : Command F}
  {p u : Mem ℕ} {g : Mem Bool}
open Classical
variable {o₁ o₂ : Mem Bool} {S T : Finset ℕ}
variable {v' p' : Mem ℕ} {Q S' : Tape F} {q' : Command F} {a d f : ℕ}
open Windows.Pending (Action Hierarchy Schedule Legal Room stamps clock bulk mode fst snd adds unit common_schedule)

def Timed (Q : Tape F) (l : ℕ) := ∀ i j, i < j → j < l → Compare (Q i) (Q j)

def ticks (Q : Tape F) (i : ℕ) := marker (Q i)

theorem hit_mark : bulk (ticks Q i) = true ↔ tag (Q i) = 0 := by
  change decide _ = true ↔ _
  simp

theorem sum_mark : adds (ticks Q) l = bulks Q l := by
  apply sum_congr rfl
  intro i _
  simp only [unit,hit_mark]
  split_ifs <;> rfl

namespace Timed
variable (a₀ : Timed Q l)
include a₀

theorem order (e : j < l) (d : i ≤ j) : clock (ticks Q i) ≤ clock (ticks Q j) := by
  rcases eq_or_lt_of_le d with rfl|v
  · rfl
  exact (a₀ i j v e).1

theorem laminar : NR53.Windows.Pending.Hierarchy n m (ticks Q) l := by
  intro i a j b x y e f
  have r : Like (Q i) (Q j) := ⟨hit_mark.mp x,hit_mark.mp y,e,f⟩
  rcases lt_trichotomy i j with h|h|h
  · exact (a₀ i j h b).related r _
  · subst j;exact Or.inl (Subset.refl _)
  have z := (a₀ j i h a).related ⟨r.2.1,r.1,r.2.2.1.symm,r.2.2.2.symm⟩
    (span n m (dir (Q i)))
  rcases z with u|u|u
  · exact Or.inr (Or.inl u)
  · exact Or.inl u
  exact Or.inr (Or.inr u.symm)

theorem disjoint (v : i ∈ stamps (ticks Q) l b o r t) (y : j ∈ stamps (ticks Q) l b o r t)
    (d : i < j) : False := by
  obtain ⟨_,h,g,c,k,a⟩ := mem_filter.mp v
  obtain ⟨l',h',g',c',k',a'⟩ := mem_filter.mp y
  have n := a₀ _ _ d (mem_range.mp l')
  have z := (n.2 ⟨hit_mark.mp g,hit_mark.mp g',c.trans c'.symm,k.trans k'.symm⟩ ⟨r,a,a'⟩).1
  exact (Nat.ne_of_lt z) (h.trans h'.symm)

theorem depth : #(stamps (ticks Q) l b o r t) ≤ 1 := by
  apply card_le_one.mpr
  intro i x j y
  exact Nat.le_antisymm (Nat.le_of_not_gt (a₀.disjoint y x)) (Nat.le_of_not_gt (a₀.disjoint x y))

end Timed

end

/-! Convert geometry and counts of an issued tape directly to the hypotheses of the online numerical algorithm. The tape itself is a proof device. -/
section
open Finset NR53.Held.Online.Sweep
open Windows.Pending (span)
variable {F X : Type} [Field F] [DecidableEq F]
  {n m k i j h r s t w l : ℕ} {B A : Grid F}
  {b o : Bool} {z y : Frame F} {v : F} {q : Command F}
  {p u : Mem ℕ} {g : Mem Bool}
open Classical
variable {o₁ o₂ : Mem Bool} {S T : Finset ℕ}
variable {v' p' : Mem ℕ} {Q S' : Tape F} {q' : Command F} {a d f : ℕ}
open Windows.Pending (Action Hierarchy Schedule Legal Room stamps clock bulk mode fst snd adds unit common_schedule)

section
open Alarm.Pilot (fetch message)

def replay (n m s l : ℕ) (Q : Sweep.Tape F) (B : Grid F) : Alarm.Pilot.Tape F :=
  (((n,m),s,l),Q,B)

theorem accept (y : Valid Q (init n m B) l) :
    Accepts (fetch F) (replay n m s l Q B) := by
  intro i h
  rw [fetch_frames,message]
  exact y i h

theorem Timed.run (a : Timed Q l) (x : Room n m s) (y : Valid Q (init n m B) l)
    (u : bulks Q l ≤ n) (v : bulks Q l ≤ m) :
    LegalRun (fetch F) (replay n m s l Q B) 1 := by
  have r := accept (s:=s) y
  have q : actions (fetch F) (replay n m s l Q B) = ticks Q := fetch_actions
  apply r.common x
  · unfold Forests; rw [q];exact a.laminar
  · intro i _ j h d
    rw [message,message]
    exact a.order h d
  · intro b o r _ t
    rw [q];exact a.depth
  · rw [q];exact sum_mark.trans_le u
  rw [q];exact sum_mark.trans_le v

end

/-! A linear bound in the horizon. It also covers a horizon greater than the number of rows without charging a second factor for the number of windows. -/
section
open Alarm.Pilot (fetch message tape_time)
open Windows.Pending (charge work one_scale coarse total last_le)
variable {δ : ℝ}

/-! Read off the scalar and batched contribution of an actual held replay, with at most a linear number of local and full transfers. The cost bound is affine in the number of time intervals. -/
theorem line_eq :
    lineWork (fetch F) (replay m n s l Q B) =
      localCount Q l true * n + localCount Q l false * m := by
  rw [lineWork_eq]
  simp only [message,localCount,hits_eq]
  rfl

theorem effort_le (e : m ≤ n) (a : localCount Q l true ≤ 2*m)
    (b : localCount Q l false ≤ 2*n) (d : bulks Q l ≤ m) :
    effort (fetch F) (replay m n s l Q B) ≤ l+6*(m*n) := by
  have y : actions (fetch F) (replay m n s l Q B) = ticks Q := fetch_actions
  rw [effort,line_eq,y,sum_mark]
  unfold Windows.Pending.work
  dsimp only [replay]
  have u := Nat.add_le_add (Nat.mul_le_mul_right n a) (Nat.mul_le_mul_right m b)
  have w := Nat.mul_le_mul (Nat.add_le_add e (Nat.le_refl n)) d
  exact (Nat.add_le_add (Nat.add_le_add le_rfl u) w).trans_eq (by ring)

/-! Retimestamp an online stream by the smaller of its logical time and the number of earlier bulk operations. Both counters are available before the next operation. -/
def retag (k : ℕ) (q : Command F) : Command F :=
  (((min (time q) k,tag q),q.1.2),q.2)

def metered (Q : Tape F) : Tape F := fun i => retag (bulks Q i) (Q i)

def afterCount (k : ℕ) (q : Command F) :=
  k + (if tag q = 0 then 1 else 0)

theorem count_next (Q : Tape F) (i : ℕ) :
    bulks Q (i+1) = afterCount (bulks Q i) (Q i) := by
  unfold bulks hits afterCount
  rw [sum_range_succ]
  split_ifs <;> rfl

theorem count_mono (Q : Tape F) : Monotone (bulks Q) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [count_next]
  exact Nat.le_add_right _ _

theorem metered_timed (e : Timed Q l) : Timed (metered Q) l := by
  intro i j a b
  have p := e i j a b
  refine ⟨min_le_min p.1 (count_mono Q a.le),fun h g => ?_⟩
  have u : Like (Q i) (Q j) := h
  have v := p.2 u g
  have t : bulks Q i < bulks Q j := by
    refine lt_of_lt_of_le ?_ (count_mono Q a)
    rw [count_next,afterCount,ite_eq_left u.1]
    exact Nat.lt_succ_self _
  exact ⟨lt_min (lt_of_le_of_lt (min_le_left _ _) v.1)
    (lt_of_le_of_lt (min_le_right _ _) t),v.2⟩

theorem metered_until (Q : Tape F) (w : ∀ i < l, time (Q i) ≤ t)
    (a : bulks Q l ≤ m) (v : i < l) : time (metered Q i) ≤ min t m :=
  min_le_min (w _ v) ((count_mono Q v.le).trans a)

theorem metered_frames (Q : Tape F) (z : Frame F) (i : ℕ) :
    frames (metered Q) z i = frames Q z i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change update (frames (metered Q) z i) _ = _
    rw [ih];rfl

theorem metered_values (Q : Tape F) (B : Grid F) (i : ℕ) :
    values (metered Q) B i = values Q B i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change explicit (values (metered Q) B i) _ = _
    rw [ih];rfl

theorem metered_valid (a : Valid Q z l) : Valid (metered Q) z l := by
  intro i h
  rw [metered_frames]
  have x := a i h
  exact ⟨x.send,x.pair,x.one,x.two,x.diff,x.left,x.right,x.centered,x.source,
    fun v => ⟨(x.query v).source,(x.query v).row,(x.query v).col,
      (x.query v).left,(x.query v).right⟩⟩

theorem metered_run (a : Timed Q l) (x : Room m n s) (y : Valid Q (init m n B) l)
    (u : bulks Q l ≤ m) (v : m ≤ n) :
    LegalRun (fetch F) (replay m n s l (metered Q) B) 1 :=
  (metered_timed a).run x (metered_valid y) u (u.trans v)

end

end

end NR53.Held.Online.Flex.Mass
