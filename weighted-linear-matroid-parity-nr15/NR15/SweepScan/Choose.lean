import NR15.SweepScan.Paid
import NR53.Argmax
import NR53.SeatsCount
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Rake

open NR53 NR53.Front NR15.Scan Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {i j k l n m h r t : ℕ} {a : Desk F} {x : Front.Data F}
  {z : Front.Job F} {K : Mem Bool} {σ w : Mem ℕ}
variable {c : Window} {d : Desk F} {e : Window}

def inside (x : Front.Data F) (h i : ℕ) : Bool :=
  decide (x.2.1 i = h) && !(decide (i = h))

def tone (x : Front.Data F) (i : ℕ) : Bool := decide (i < x.1.2)

def sample (x : Front.Data F) (h : ℕ) (c : Bool) :=
  largest (fun i => inside x h i && (tone x i == c)) (fun _ => 0) x.1.1

def choose (x : Front.Data F) (h : ℕ) (i : ℕ) :=
  if i < x.1.1 then (if inside x h i then sample x h (tone x i) else i) else 0

theorem specimen (p : i < x.1.1) (q : inside x h i) :
    let j := sample x h (tone x i)
    j < x.1.1 ∧ inside x h j ∧ tone x j = tone x i := by
  let g := fun a => inside x h a && (tone x a == tone x i)
  have v := (largest_spec g (fun _ => 0) _ i p (by simp [g,q])).1
  have w : sample x h (tone x i) < x.1.1 := by
    rcases largest_bound g (fun _ => 0) x.1.1 with u|u
    · exact u
    change sample x h (tone x i) = 0 at u
    omega
  exact ⟨w,(Bool.and_eq_true _ _).mp v |>.1,
    beq_iff_eq.mp ((Bool.and_eq_true _ _).mp v).2⟩

theorem picked (x : Front.Data F) (h i : ℕ) :
    let j := Scan.repr x (choose x h) i
    j = i ∨
      (i < x.1.1 ∧ x.2.1 i = h ∧ i ≠ h ∧ j < x.1.1 ∧ x.2.1 j = h ∧ j ≠ h ∧
       tone x j = tone x i ∧ j = sample x h (tone x i)) := by
  dsimp only [Scan.repr,choose]
  by_cases p : i < x.1.1
  · by_cases q : inside x h i
    · obtain ⟨s,t,u⟩ := specimen p q
      simp only [ite_eq_left p,ite_eq_left q]
      simp only [inside,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not] at q t
      exact .inr ⟨p,q.1,q.2,s,t.1,t.2,u,trivial⟩
    · simp [p,q]
  simp [p]


end NR15.Rake
