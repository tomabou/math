import NR15.Scan.Visit
import NR15.Jump.Gates
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Rake

open NR53 NR53.Front NR15.Scan Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {i j k l n m h b p q u v r t : ℕ} {a : Desk F} {x : Front.Data F}
  {seed : Desk F} {z : Front.Job F} {K : Mem Bool} {σ w : Mem ℕ}

def passes (x : Front.Data F) := (3*x.1.2+1)*2

theorem count_eq (x : Front.Data F) : count x = passes x * x.1.1 := by
  unfold count passes
  ring

def sequence (seed : Desk F) (x : Front.Data F) :=
  scan seed (fun i a => visit (jobs x i a))

def desk (seed : Desk F) (x : Front.Data F) (r i : ℕ) := sequence seed x (r*x.1.1 + i)
def burn (x : Front.Data F) (r i : ℕ) (a : Desk F) : Front.Job F :=
  ((x,a),2+(r*x.1.1 + i),i)

theorem job (q : i < x.1.1) :
    jobs x (r*x.1.1+i) a = burn x r i a := by
  simp [jobs,burn,Nat.mul_add_mod,Nat.mod_eq_of_lt q]

theorem step (q : i < x.1.1) :
    desk seed x r (i+1) = visit (burn x r i (desk seed x r i)) := by
  rw [desk,← Nat.add_assoc,sequence,scan,job q];rfl

theorem next (p : i ≤ j) (q : j ≤ x.1.1) (d : desk seed x r i = a)
    (m : ∀ k, i ≤ k → k < j → eligible x a k = false) :
    desk seed x r j = a := by
  induction j, p using Nat.le_induction with
  | base => exact d
  | succ j p ih =>
    rw [step q,ih (Nat.le_of_succ_le q) (fun k u v => m k u (by omega))]
    simp [visit,burn,point,m j p (by omega)]

theorem time_lt (p : r < passes x) (q : i < x.1.1) :
    r*x.1.1 + i < count x := by
  rw [count_eq]
  exact lt_of_lt_of_le (Nat.add_lt_add_left q _) (by
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right x.1.1 p)

theorem pass_end (x : Front.Data F) (r : ℕ) : desk seed x (r+1) 0 = desk seed x r x.1.1 := by
  rw [desk,desk,Nat.add_zero,Nat.succ_mul]

def remaining (K : Mem Bool) (a : Desk F) (i : ℕ) : Bool := K i || !(a.1 i).1

theorem jumps {i j : ℕ} (e : Jump.First (remaining K a) x.1.1 i j)
    (d : desk seed x r i = a) : desk seed x r j = a := by
  apply next e.1 e.2.1 d
  intro k b q
  have g := e.2.2.2 k b q
  cases h : (a.1 k).1 <;> simp [remaining,eligible,h] at g ⊢


end NR15.Rake
