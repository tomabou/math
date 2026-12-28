import GMP.Screen.Start
import GMP.Screen.Offer

/-!
# Greedy in reverse label order

Use the labels of the original array. Keep it intact in case the
cardinality test fails. A trial at step i uses label m - (i + 1).
We use one addition and one truncated subtraction and bind both
results.
-/

namespace GMP.Screen

open GMP.Execution GMP.Reduction.ArrayCode

abbrev Context := GMP.Input × ℕ
abbrev State := Context × Greedy.Working

def step : P (ℕ × State) State :=
  .bind (.idx .add (.fst .arg) (number 1)) <|
  .bind (.idx .sub (.snd (.fst (.snd (.fst .arg)))) (.snd .arg)) <|
  .input (.comp (.split (.comp .fst .snd) .arg) .swap) <|
  offer (.snd (.fst .arg))

def sweep : P Context State :=
  .pipe (start (.fst (.fst .arg)) (.snd .arg)) (.loop (.snd (.fst .arg)) step)

def pairs : T GMP.Input ℕ :=
  .bind (.size (.snd .arg)) (.idx .div (.snd .arg) (number 4))

def scan : P GMP.Input (GMP.Input × Array Bool) :=
  .bind pairs (.output sweep (.split .fst .snd))

theorem pairs_run (x : GMP.Input) : val pairs x = numPairs x.2 := rfl

theorem step_run (i : ℕ) (w : State) :
    let a := Greedy.offer w.1.1.2 (w.1.2-(i+1)) w.2
    run step (i,w) = ((w.1,a.1),a.2+4) := by
  have one : val (.idx .add (.fst .arg) (number 1)) (i,w) = (i+1,1) := rfl
  have two : val (.idx .sub (.snd (.fst (.snd (.fst .arg)))) (.snd .arg))
      ((i,w),i+1) = (w.1.2-(i+1),1) := rfl
  simp only [step,run_bind,Cost.bind,one,two,run_input,offer_run,Transfer.run,ReadView.run,keep]
  exact Prod.ext rfl (by dsimp only; omega)

variable {n m : ℕ} (G : Instance (Fin n) (Fin m))

def Good (i : ℕ) (w : State) : Prop :=
  w.1 = (GMP.encode G,m) ∧ ∃ J : Finset (Fin m), Greedy.Snapshot G J w.2 ∧
    ∀ j ∈ J, m - i ≤ j.val

theorem advance (i : ℕ) (hi : i < m) (w : State) (hw : Good G i w) :
    Good G (i+1) (run step (i,w)).1 ∧ (run step (i,w)).2 ≤ 93+28*Time.width n := by
  obtain ⟨env,J,prior,small⟩ := hw
  let p : Fin m := ⟨m-(i+1),by omega⟩
  have fresh : p ∉ J := by
    intro b
    have := small p b
    dsimp [p] at this
    omega
  obtain ⟨new,cost⟩ := prior.offer fresh
  simp only [step_run,env]
  refine ⟨⟨rfl,Greedy.next G J p,new,?_⟩,?_⟩
  · intro j hj
    have sub : Greedy.next G J p ⊆ insert p J := by
      unfold Greedy.next
      split
      · exact Finset.Subset.refl _
      exact Finset.subset_insert _ _
    rcases Finset.mem_insert.mp (sub hj) with rfl|h
    · exact le_rfl
    have := small j h
    omega
  dsimp only [p] at cost
  omega

/-- The returned input is the original array. The count here is the
length of the scalar event list, including the two reverse-index binds. -/
theorem scan_spec :
    ∃ J : Finset (Fin m), G.Feasible J ∧
      (run scan (GMP.encode G)).1 = (GMP.encode G,GMP.mask J) ∧
      (run scan (GMP.encode G)).2 ≤ 15+10*n+98*m+28*m*Time.width n := by
  let init : State := ((GMP.encode G,m),(Greedy.start n).1,Array.replicate m false)
  have zero : Good G 0 init := by
    refine ⟨rfl,∅,Greedy.initial G,?_⟩
    simp
  obtain ⟨⟨same,J,⟨bits,c,st⟩,_⟩,price⟩ :=
    loop_bound (body := fun i z => run step (i,z)) (Good G) zero (advance G)
  have hn : (GMP.encode G).1 = n := rfl
  have size : numPairs (GMP.encode G).2 = (m,3) := numPairs_encode G
  have initial := (Greedy.start_spec n).2
  refine ⟨J,st.feasible,?_⟩
  simp only [scan,run_bind,pairs_run,size,run_output,Transfer.run,sweep,run_pipe,
    start_run,Cost.bind,keep,ReadView.run,Cost.alloc,hn,run_loop]
  dsimp only [init] at same bits
  rw [same,bits]
  refine ⟨rfl,?_⟩
  change 3 + (( (Greedy.start n).2 + (1+3*m) + 1) +
    (Cost.loop m (fun i z => run step (i,z)) init).2 + 1) + 1 ≤ _
  rw [show 15+10*n+98*m+28*m*Time.width n =
      15+10*n+3*m+m*(93+28*Time.width n+2) by ring]
  omega

end GMP.Screen
