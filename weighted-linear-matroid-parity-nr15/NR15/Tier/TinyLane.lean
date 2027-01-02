import NR15.Trace.Replay
import NR53.PileCount
import NR53.PrefixCost
import NR53.BisectCost

/-! Each paired reset is a shear with an unchanged pivot.
A maximal run at the same pivot is evaluated from two cumulative
entries. We charge only the start of the run. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Tiny
open NR53 NR53.Phys NR53.Front
variable {F : Type} [Field F]
abbrev Lane (F : Type) := ℕ × ℕ × Pile F
variable (x : Lane F)
abbrev pile := x.2.2
abbrev key := x.1
abbrev size := (pile x).2.1
def lead (b : ℕ) := if b = size x then x.2.1 else ((pile x).2.2 b).2.1
def gain (b : ℕ) := ((pile x).2.2 b).2.2.1
def total (b : ℕ) := (Pile.prefixAt (pile x) b).2.2
def seen (b : ℕ) := (Pile.prefixAt (pile x) b).2.1
def credit (b : ℕ) := Pile.streaks (Pile.sliceAt (pile x) (size x - b)) (key x) (lead x b)

structure Valid (x : Lane F) : Prop where
  sums : Pile.Sums (key x) (pile x)
  depth : TrueBelow (pile x)

theorem max_credit : credit x (size x) = Pile.streaks (pile x) (key x) x.2.1 := by
  simp [credit,lead,Pile.slice_zero]

theorem credit_step {b : ℕ} (u : b < size x) :
    credit x (b+1) = credit x b +
      if lead x (b+1) = key x ∧ (b = 0 ∨ lead x b ≠ key x) then 1 else 0 := by
  let y := Pile.sliceAt (pile x) (size x - (b+1))
  have e : y.2.1 = b+1 := by rw [show y = _ from rfl,Pile.slice_height];unfold size at *;omega
  have g : y.2.2 = (pile x).2.2 := by unfold y Pile.sliceAt;split <;> rfl
  have t : (Pile.top y).2.1 = lead x b := by
    simp [Pile.top,Pile.datum,e,g,lead,u.ne]
  have k : Pile.sliceAt (pile x) (size x-b) = Pile.pop y := by
    unfold y
    rw [Pile.slice_agrees,Pile.slice_agrees,show size x-b=size x-(b+1)+1 by omega,
      Function.iterate_succ_apply']
  change Pile.streaks y (key x) _ = _ + _
  rw [Pile.runs_pop (by omega : 0 < y.2.1),credit,k,Pile.starts,t,e]
  simp

theorem credit_mono {a b : ℕ} (h : a ≤ b) (u : b ≤ size x) : credit x a ≤ credit x b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b h ih => exact (ih (by omega)).trans (by rw [credit_step x u];omega)

variable {x}

theorem Valid.sum {b : ℕ} (v : Valid x) (h : b < size x) :
    total x (b+1) = total x b + gain x b :=
  congrArg (fun p => p.2.2) (v.sums b h)

theorem Valid.delta {b : ℕ} (v : Valid x) (h : b < size x) :
    seen x (b+1) = seen x b + if lead x b = key x then ((pile x).2.2 b).1 else 0 := by
  have y := congrArg (fun p => p.2.1) (v.sums b h)
  simpa only [seen,lead,ite_eq_right h.ne,eq_comm] using y

theorem Valid.mono {a b : ℕ} (v : Valid x) (h : a ≤ b) (u : b ≤ size x) : seen x a ≤ seen x b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b h ih => exact (ih (by omega)).trans (by rw [v.delta u];omega)

def test (x : Lane F) (b r : ℕ) := decide (seen x (r+1) = seen x b)
def skip (x : Lane F) (b : ℕ) := Bisect.boundary (test x b) (b-1)

theorem skip_spec (x : Lane F) {b : ℕ} (p : 0 < b) :
    skip x b < b ∧ seen x (skip x b+1) = seen x b ∧
      (0 < skip x b → seen x (skip x b) ≠ seen x b) := by
  have s := Bisect.spec (f:=test x b) (n:=b-1)
    (by simp [test,Nat.sub_add_cancel p])
  refine ⟨lt_of_le_of_lt s.1 (by omega),of_decide_eq_true s.2.1,fun u => ?_⟩
  have k := s.2.2 u
  change decide (seen x (skip x b-1+1) = seen x b) = false at k
  rw [Nat.sub_add_cancel u,decide_eq_false_iff_not] at k
  exact k

theorem Valid.clear (v : Valid x) {b r : ℕ} (u : b ≤ size x)
    (l : skip x b < r) (g : r < b) : lead x r ≠ key x := by
  intro e
  have a := v.mono (show skip x b+1 ≤ r from l) (g.le.trans u)
  have c := v.mono (show r+1 ≤ b from g) u
  rw [v.delta (g.trans_le u),ite_eq_left e] at c
  rw [(skip_spec x (show 0 < b by omega)).2.1] at a
  exact Nat.ne_of_gt (show 0 < r by omega)
    ((v.depth r (g.trans_le u)).mp (by omega))

theorem Valid.before (v : Valid x) {b : ℕ} (u : b ≤ size x) (p : 0 < b) :
    skip x b = 0 ∨ lead x (skip x b) = key x := by
  obtain ⟨l,s,y⟩ := skip_spec x p
  by_cases e : skip x b = 0
  · exact .inl e
  refine .inr (by_contra fun n => ?_)
  rw [v.delta (l.trans_le u),ite_eq_right n,add_zero] at s
  exact y (Nat.pos_of_ne_zero e) s

end NR15.Tier.Tiny
