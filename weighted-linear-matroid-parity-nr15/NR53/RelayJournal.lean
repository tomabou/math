import NR53.RelayCredit
import NR53.RelayDispatch

/-! Execute a stream of clock instructions. The proof sums the charges on precisely the actual states encountered. No future scheduled price or contact is required to answer a call. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm.Relay
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j h r s t w c l : ℕ}
variable {u : Plan} {z : Banks} {P : Clocks} {K : Keys} {Q V : Axis}
  {a : Front.Drive F} {v : Held.Frame F} {g : Routing}
variable {x : Book} {d d' : Data} {q : Order} {p : Scan F} {r₀ : Jump} {y : State} {B : ℝ}
variable {b₀ : Initial} {ops : Mem Order} {board : Mem (Held.Frame F)} {ref : Mem (Front.Drive F)}

def record (p : Scan F) (b : Initial) (ops : Mem Order) (board : Mem (Held.Frame F)) :=
  scan (beginning b) (fun i s => serve p s.1 (ops i) (board i))

def job (p : Scan F) (b : Initial) (ops : Mem Order) (board : Mem (Held.Frame F))
    (i : ℕ) : Job F :=
  ((record p b ops board i).1,ops i,board i)

def amount (p : Scan F) (b : Initial) (ops : Mem Order) (board : Mem (Held.Frame F))
    (w i : ℕ) := used p (record p b ops board i).1 (ops i) (board i) w

attribute [local irreducible] serve boot
theorem record_step :
    record p b₀ ops board (i+1) =
      serve p (record p b₀ ops board i).1 (ops i) (board i) := by rw [record,scan]

theorem record_plan : (record p b₀ ops board i).1.1 = (boot b₀).1 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [record_step,same_plan,ih]

def Accounted (p : Scan F) (c : ℕ) (b : Initial) (ops : Mem Order)
    (board : Mem (Held.Frame F)) (ref : Mem (Front.Drive F)) (w i : ℕ) :=
  ∃ d, Agree (record p b ops board i).1 d ∧ view d = model b ops ref i ∧
    (∑ j ∈ Finset.range i, amount p b ops board w j) + credit c w (boot b).1 d ≤
      ∑ j ∈ Finset.range i, charge c w (boot b).1 (ops j)

theorem Valid.account (h : Valid b₀ ops board ref w n) (b : Performs p c) (l : i ≤ n) :
    Accounted p c b₀ ops board ref w i := by
  induction i with
  | zero =>
    refine ⟨fresh b₀,initial b₀,rfl,?_⟩
    have z : load (boot b₀).1 (fresh b₀) = 0 := empty_load b₀
    simp [credit,z]
  | succ i ih =>
    obtain ⟨d,s,t,m⟩ := ih (Nat.le_of_succ_le l)
    obtain ⟨d',g,r,e⟩ := correct b s ((h i l).real record_plan t)
    rw [record_plan] at e
    refine ⟨d',?_,by rw [r.after,t];rfl,?_⟩
    · rw [record_step];exact g
    rw [sum_range_succ,sum_range_succ]
    unfold amount at m ⊢
    omega

end NR53.Alarm.Relay
