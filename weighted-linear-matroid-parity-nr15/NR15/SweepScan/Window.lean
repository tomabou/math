import NR15.SweepScan.Passive

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Rake

open NR53 NR53.Front NR15.Scan Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {i j k l n m h r t : ℕ} {a : Desk F} {x : Front.Data F}
  {seed : Desk F} {z : Front.Job F} {K : Mem Bool} {σ w : Mem ℕ}

abbrev Window := ℕ × ℕ × Mem ℕ

def pass (c : Window) := c.1
def here (c : Window) := c.2.2 c.2.1

def like (x : Front.Data F) (σ : Mem ℕ) (a : Desk F) (c : Window) :=
  Jump.Chain (keep x σ) (remaining (keep x σ) a) x.1.1 c.2.2 ∧
    Jump.Valid (keep x σ) (remaining (keep x σ) a) x.1.1 c.2.1

structure Core (seed : Desk F) (x : Front.Data F) (σ : Mem ℕ) : Prop where
  flat : Scan.flat x σ seed
  active : ∀ k, k < count x → eligible x (sequence seed x k) (k % x.1.1) →
    nonzero (jobs x k (sequence seed x k))

theorem Core.safe (g : Core seed x σ) (f : Fit x h σ) (u : k ≤ count x) :
    Scan.flat x σ (sequence seed x k) := by
  induction k with
  | zero => exact g.flat
  | succ k ih =>
    have a : 0 < x.1.1 := Nat.pos_of_ne_zero fun e => by simp [count,e] at u
    have t := ih (by omega)
    rw [sequence,scan,visit]
    split
    · exact f.write t _ (Nat.mod_lt k a)
    exact t

theorem Core.valid (g : Core seed x σ) (f : Fit x h σ) (q : k < count x) :
    Valid σ h (jobs x k (sequence seed x k)) :=
  ⟨f,g.safe f q.le,Nat.mod_lt k (Nat.pos_of_ne_zero fun e => by simp [count,e] at q),
    g.active k q⟩

structure At (seed : Desk F) (x : Front.Data F) (h : ℕ) (σ : Mem ℕ) (a : Desk F) (c : Window) : Prop where
  good : Core seed x σ
  fit : Fit x h σ
  running : c.1 < passes x
  valid : like x σ a c
  result : desk seed x c.1 (here c) = a

def endAt (x : Front.Data F) : Window := (passes x,0,fun _ => 0)

inductive Ok (seed : Desk F) (x : Front.Data F) (h : ℕ) (σ : Mem ℕ) : Desk F → Window → Prop
  | ready {a c} (p : At seed x h σ a c) : Ok seed x h σ a c
  | done (g : Core seed x σ) (f : Fit x h σ) : Ok seed x h σ (sequence seed x (count x)) (endAt x)

variable {c : Window}

namespace At
variable (p : At seed x h σ a c)
include p

theorem jump : Jump.First (remaining (keep x σ) a) x.1.1 c.2.1 (here c) :=
  p.valid.1.cursor p.valid.2

theorem limit : here c ≤ x.1.1 := p.jump.2.1

theorem safe : flat x σ a := by
  rw [← p.result]
  apply p.good.safe p.fit
  have u := Nat.mul_le_mul_right x.1.1 p.running
  rw [Nat.succ_mul] at u
  exact (Nat.add_le_add_left p.limit _).trans (u.trans_eq (count_eq x).symm)

theorem valid_job (q : here c < x.1.1) :
    Valid σ h (burn x c.1 (here c) a) := by
  have l := p.good.valid p.fit (time_lt p.running q)
  rw [job q,show sequence seed x (c.1*x.1.1+here c) = a from p.result] at l
  exact l

theorem front (q : here c < x.1.1) :
    desk seed x c.1 (here c+1) = visit (burn x c.1 (here c) a) := by
  rw [step q,p.result]
end At

def start (x : Front.Data F) : Window := (0,0,Jump.tabId x.1.1)

theorem first (g : Sound x) (f : Fit x h σ) :
    At (setup x) x h σ (setup x) (start x) := by
  have e : remaining (keep x σ) (setup x) = fun _ => true := by ext; simp [remaining,setup]
  refine ⟨⟨f.setup,g.active⟩,f,show 0 < (3*x.1.2+1)*2 by omega,?_,?_⟩
  · unfold like
    rw [e]
    exact ⟨Jump.start _ _,Nat.zero_le _,Or.inl (Or.inl rfl)⟩
  simp [start,desk,here,Jump.tabId,tab,sequence,scan]


end NR15.Rake
