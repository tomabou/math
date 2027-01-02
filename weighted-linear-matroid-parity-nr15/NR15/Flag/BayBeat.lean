import NR15.Flag.BayStream
import NR15.Flag.RidgeTime
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ridge
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Tier.Fold
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N i j k l n m o t : ℕ}
    {x : Cabinet F} {p : Level.Sound N x} {q r s : Slot x} {c d : Bool}

def late (r : Slot x) := decide (top r < bot r)
def turn (r : Slot x) := if top r < bot r then 1 else 0
def slotAt (p : Level.Sound N x) (q : Slot x) (i : ℕ) := cell p q (clock p q i)
def paleAt (p : Level.Sound N x) (q : Slot x) (i : ℕ) :=
  decide (start p (slotAt p q i) < i)

structure Beat (p : Level.Sound N x) (q : Slot x) (r : Slot x) (d : Bool) (i : ℕ) : Prop where
  sub : under p q r
  openAt : d = true → top r < bot r
  time : i = start p r + d.toNat

theorem closedAt (p : Level.Sound N x) (r : Slot x) :
    finish p r = start p r + (late r).toNat + 1 := by
  rw [local_span]
  unfold late width
  split <;> rename_i e <;> simp [e,Nat.add_assoc]

theorem one (s : under p q r) : Beat p q r false (start p r) :=
  ⟨s,fun h => Bool.noConfusion h,rfl⟩
theorem two (s : under p q r) (w : top r < bot r) :
    Beat p q r true (start p r + 1) := ⟨s,fun _ => w,rfl⟩
theorem end_beat (s : under p q r) :
    Beat p q r (late r) (finish p r-1) :=
  ⟨s,of_decide_eq_true,by rw [closedAt];omega⟩

namespace Beat
variable (u : Beat p q r d i)
include u

theorem quota : d.toNat < width r := by
  cases d
  · unfold width;split <;> decide
  simp [width,u.openAt rfl]

theorem after : i < finish p r := by
  rw [u.time,local_span]
  exact Nat.add_lt_add_left u.quota _

theorem bound : i < finish p q := by
  have e : Ridge.time p q (pos p r+1) = finish p r := u.sub.prefix_time le_rfl
  exact u.after.trans_le (e.ge.trans
    ((regular p q).mono (Nat.succ_le_succ u.sub.time) le_rfl))

theorem loc : slotAt p q i = r := by
  have y : Ridge.time p q (pos p r) = start p r := u.sub.prefix_time (Nat.le_succ _)
  have z : Ridge.time p q (pos p r+1) = finish p r := u.sub.prefix_time le_rfl
  have x := u.time
  rw [slotAt,clock_eq u.sub.time (by omega) (u.after.trans_eq z.symm),cell_here u.sub]

theorem phase : paleAt p q i = d := by
  rw [paleAt,u.loc,u.time]
  cases d <;> simp

theorem unique (v : Beat p q s c i) : r=s ∧ d=c :=
  ⟨u.loc.symm.trans v.loc,u.phase.symm.trans v.phase⟩

theorem locate_prev (e : 0 < i) :
    (d = true ∧ Beat p q r false (i-1)) ∨
    (d = false ∧ ∃ s, line p r s ∧ Beat p q s (late s) (i-1)) := by
  cases d
  · have t : i = start p r := u.time
    have m : 0 < pos p r := by
      by_contra! h
      rw [start,Nat.eq_zero_of_le_zero h,(regular p r).start] at t
      omega
    obtain ⟨s,w⟩ := line.exists_iff.mpr m
    rw [t,order w]
    exact .inr ⟨rfl,s,w,end_beat (u.sub.trans w.under)⟩
  have t : i = start p r+1 := u.time
  rw [t,Nat.add_sub_cancel]
  exact .inl ⟨rfl,one u.sub⟩

end Beat

theorem exists_beat (g : i < finish p q) : ∃ r d, Beat p q r d i := by
  obtain ⟨k,u,y,f⟩ := time_locate g
  have b := Nat.le_of_lt_succ u
  have a := (current b).1
  rw [← start_at b] at y
  rw [← finish_at b,local_span,width] at f
  rcases y.lt_or_eq with e|e
  · split at f
    next v =>
      exact ⟨_,true,a,fun _ => v,show i = start _ _ + 1 by omega⟩
    omega
  exact ⟨_,false,e ▸ one a⟩

theorem actual (g : i < finish p q) : Beat p q (slotAt p q i) (paleAt p q i) i := by
  obtain ⟨r,d,h⟩ := exists_beat g
  rw [h.loc,h.phase]
  exact h

end NR15.Flag.Aux.Ridge
