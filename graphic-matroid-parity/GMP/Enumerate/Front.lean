import GMP.Enumerate.Winner
import GMP.Screen.Scan

/-!
# An executable fallback for a fixed number of labels

First test m ≤ L. Only on success does a loop of m scalar doublings
form the number of trials. The candidate number is the outer loop
index. All data-dependent work uses the original scalar language.
-/

namespace GMP.Enumerate

open GMP.Execution GMP.Reduction.ArrayCode GMP.Screen

/-- One doubling costs an addition and an assignment. -/
def twice : P (ℕ × ℕ × ℕ) (ℕ × ℕ) :=
  .bind (.idx .add (.snd (.snd .arg)) (.snd (.snd .arg)))
    (.value (.split (.comp .snd .fst) .arg))

def trials : P ℕ ℕ :=
  .input (.save .index (number 1)) (.output (.loop (.fst .arg) twice) .snd)

def initial : P TaskInput Holding :=
  .output (.extend .bit (.snd .arg) (flag false))
    (.comp .swap (.split (.save .index (number 0)) .arg))

def launch : P TaskInput (ℕ × Holding) :=
  .invoke .index (.snd .arg) trials (.input .swap (.frame initial))

def answer (b : Bool) : M Holding (Answer × Bool) :=
  .comp .swap (.comp (.split .fst .fst) (.save .bit (flag b)))

def search : P TaskInput (Answer × Bool) :=
  .pipe launch (.output winner (answer true))

def front (L : ℕ) : P GMP.Input (Answer × Bool) :=
  .bind pairs <| .branch (.idx .le (.snd .arg) (number L))
    search (.output initial (answer false))

theorem trials_run (m : ℕ) : run trials m = (2^m,4*m+1) := by
  have step (i x y : ℕ) : run twice (i,x,y) = ((x,y+y),2) := rfl
  have rounds (j : ℕ) :
      Cost.loop j (fun i z => run twice (i,z)) (m,1) = ((m,2^j),4*j+1) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Cost.loop_succ,ih]
      simp only [step,pow_succ,Nat.mul_two,Prod.mk.injEq,true_and]
      omega
  simp only [trials,run_input,run_output,run_loop,Transfer.run,ReadView.run,number,rounds]

theorem initial_run (x : GMP.Input) (m : ℕ) :
    run initial (x,m) = (((Array.replicate m false,0),x,m),1+3*m) := by
  have h := run_extend (.bit (F := K)) rfl (.snd (.arg (X := TaskInput))) (flag false) (x,m)
  simp only [initial,run_output,h]
  rfl

theorem launch_run (x : GMP.Input) (m : ℕ) :
    run launch (x,m) = ((2^m,(Array.replicate m false,0),x,m),7*m+3) := by
  have invoke {X W Y Z : Type} (d : ScalarTrace.Format K false W) (v : V X W)
      (p : P W Y) (q : P (X × Y) Z) (y : X) :
      run (.invoke d v p q) y = Cost.bind (run p (v.run y)) (fun z => run q (y,z)) :=
    erase_join _ _
  simp only [launch,invoke,ReadView.run,trials_run,Cost.bind,run_input,run_frame,
    Transfer.run,initial_run]
  exact Prod.ext rfl (by dsimp only; omega)

variable {n m : ℕ} (G : Instance (Fin n) (Fin m))

theorem search_spec :
    ∃ J : Finset (Fin m), G.Maximum J ∧
      (run search (GMP.encode G,m)).1 = ((GMP.encode G,GMP.mask J),true) ∧
      (run search (GMP.encode G,m)).2 ≤ 7*m+5+2^m*(2*Screen.overhead n m+2) := by
  obtain ⟨J,ok,out,cost⟩ := winner_spec G
  refine ⟨J,ok,?_⟩
  simp only [search,run_pipe,Cost.bind,launch_run,run_output,out,answer,
    Transfer.run,ReadView.run,flag]
  exact ⟨trivial,by omega⟩

def factor (L : ℕ) := 8*(2^L+1)

private theorem budget (n m L : ℕ) (small : m ≤ L) :
    7*m+13+2^m*(2*Screen.overhead n m+2) ≤ factor L * Screen.overhead n m := by
  let S := Screen.overhead n m
  have base : 7*m+13 ≤ S := by unfold S Screen.overhead; omega
  have each : 2*S+2 ≤ 3*S := by omega
  have trials := Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) small
  refine le_trans (Nat.add_le_add base (Nat.mul_le_mul trials each)) ?_
  rw [show S+2^L*(3*S) = (3*2^L+1)*S by ring]
  exact Nat.mul_le_mul_right _ (by unfold factor; omega)

/-- Exact price of bypassing the test and exact handover to the
enumeration branch. This statement omits caller events. -/
theorem front_run (L : ℕ) :
    run (front L) (GMP.encode G) =
      if m ≤ L then
        ((run search (GMP.encode G,m)).1,(run search (GMP.encode G,m)).2+6)
      else (((GMP.encode G,Array.replicate m false),false),7+3*m) := by
  have size := numPairs_encode G
  have cmp : val (.idx .le (.snd .arg) (number L)) (GMP.encode G,m) =
      (decide (m ≤ L),1) := rfl
  simp only [front,run_bind,pairs_run,size,Cost.bind,run_branch,cmp,Cost.branch,
    decide_eq_true_eq,run_output,initial_run,answer,Transfer.run,ReadView.run,flag]
  split <;> exact Prod.ext rfl (by dsimp only; omega)

/-- A failed threshold test returns the original input and an empty
mask without computing the trial count. The budget includes a following
assignment and guard on either branch. -/
theorem front_spec (L : ℕ) {n m : ℕ} (G : Instance (Fin n) (Fin m)) :
    ∃ J : Finset (Fin m), (decide (m ≤ L) = true → G.Maximum J) ∧
      ((front L).eval (GMP.encode G)).1 = ((GMP.encode G,GMP.mask J),decide (m ≤ L)) ∧
      ((front L).eval (GMP.encode G)).2.length+2 ≤ factor L * Screen.overhead n m := by
  by_cases small : m ≤ L
  · obtain ⟨J,ok,out,cost⟩ := search_spec G
    refine ⟨J,fun _ => ok,?_⟩
    change (run (front L) (GMP.encode G)).1 = _ ∧ (run (front L) (GMP.encode G)).2+2 ≤ _
    simp only [front_run,ite_eq_left small,decide_eq_true small]
    have := budget n m L small
    exact ⟨out,by omega⟩
  have zero : Array.replicate m false = GMP.mask (∅ : Finset (Fin m)) :=
    (Greedy.initial G).1
  refine ⟨∅,fun h => (small (of_decide_eq_true h)).elim,?_⟩
  change (run (front L) (GMP.encode G)).1 = _ ∧ (run (front L) (GMP.encode G)).2+2 ≤ _
  simp only [front_run,ite_eq_right small,decide_eq_false small,zero]
  refine ⟨trivial,?_⟩
  have pos : 0 < factor L := Nat.mul_pos (by decide : 0 < 8) (Nat.succ_pos (2^L))
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ pos)
  unfold Screen.overhead
  omega

end GMP.Enumerate
