import GMP.Screen.Count
import GMP.Screen.Offer
import GMP.Screen.Start

/-!
# Greedy restricted to one candidate

For loop index j consider label i if the current remainder is one,
then divide the working copy of j by two. The original input stays in
the working tuple. A successful offer changes the forest and mask
through the scalar routine used by the first screen. If the selected
labels form a forest, every such offer succeeds by heredity.
-/

namespace GMP.Enumerate

open GMP.Execution GMP.Reduction.ArrayCode GMP.Screen

/-- This set describes a candidate in the specification. -/
def candidate (m j : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i => (j / 2^i.val) % 2 = 1

private theorem binary (m : ℕ) (A : ℕ → Prop) :
    ∃ j < 2^m, ∀ i < m, (j / 2^i) % 2 = 1 ↔ A i := by
  classical
  induction m generalizing A with
  | zero => exact ⟨0,by simp,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ m ih =>
    obtain ⟨j,bound,bits⟩ := ih (fun i => A (i+1))
    let a := if A 0 then 1 else 0
    have small : a ≤ 1 := by unfold a; split <;> omega
    refine ⟨2*j+a,by rw [pow_succ]; omega,?_⟩
    intro i hi
    cases i with
    | zero =>
      simp only [pow_zero,Nat.div_one]
      by_cases b : A 0
      · rw [show a = 1 from ite_eq_left b]
        exact iff_of_true (by omega) b
      rw [show a = 0 from ite_eq_right b]
      exact iff_of_false (by omega) b
    | succ i =>
      rw [pow_succ',← Nat.div_div_eq_div_mul,show (2*j+a)/2 = j by omega]
      exact bits i (by omega)

variable {n m : ℕ}

/-- Every possible returned mask occurs among the loop indices. -/
theorem covers (J : Finset (Fin m)) : ∃ j < 2^m, candidate m j = J := by
  obtain ⟨j,h,bits⟩ := binary m (fun i => ∃ p ∈ J, p.val = i)
  refine ⟨j,h,?_⟩
  ext p
  rw [candidate,Finset.mem_filter,bits _ p.isLt]
  exact ⟨fun ⟨_,q,hq,e⟩ => Fin.ext e ▸ hq,fun hp => ⟨Finset.mem_univ _,p,hp,rfl⟩⟩

private theorem added (S : Finset (Fin m)) (p : Fin m) :
    before S (p.val+1) = if p ∈ S then insert p (before S p.val) else before S p.val := by
  ext q
  by_cases qp : q = p
  · subst q
    by_cases h : p ∈ S <;> simp [before,h]
  have ne : q.val ≠ p.val := fun e => qp (Fin.ext e)
  have eq : q.val < p.val+1 ↔ q.val < p.val := by omega
  by_cases h : p ∈ S
  · rw [ite_eq_left h,Finset.mem_insert,or_iff_right qp]
    simp only [before,Finset.mem_filter,eq]
  rw [ite_eq_right h]
  simp only [before,Finset.mem_filter,eq]

abbrev TaskInput := GMP.Input × ℕ
abbrev Work := ℕ × TaskInput × Greedy.Working

def selected : T (ℕ × Work) Bool :=
  .bind (.idx .mod (.fst (.snd .arg)) (number 2))
    (.idx .eq (.snd .arg) (number 1))

def chooseLabel : P (ℕ × Work) (TaskInput × Greedy.Working) :=
  .branch selected
    (.input (.split .arg .snd) (offer (.snd (.fst .arg))))
    (.value (.comp .snd .snd))

def inspect : P (ℕ × Work) Work :=
  .bind (.idx .div (.fst (.snd .arg)) (number 2))
    (.input .swap (.frame chooseLabel))

def restricted : P (ℕ × TaskInput) (TaskInput × Array Bool) :=
  .pipe (.frame (start (.fst (.fst .arg)) (.snd .arg)))
    (.output (.loop (.snd (.fst (.snd .arg))) inspect)
      (.comp .snd (.split .arg .snd)))

theorem inspect_run (i : ℕ) (w : Work) :
    let z := if w.1 % 2 = 1 then Greedy.offer w.2.1.1.2 i w.2.2 else Cost.ret w.2.2
    run inspect (i,w) = ((w.1/2,w.2.1,z.1),z.2+6) := by
  have div : val (.idx .div (.fst (.snd .arg)) (number 2)) (i,w) = (w.1/2,1) := rfl
  have bit : val selected (i,w) = (decide (w.1%2 = 1),3) := rfl
  simp only [inspect,run_bind,div,run_input,Transfer.run,run_frame,chooseLabel,
    run_branch,bit,Cost.bind,Cost.branch,decide_eq_true_eq,offer_run,ReadView.run,
    keep,run_value,Cost.ret]
  split <;> first | rfl | exact Prod.ext rfl (by dsimp only; omega)

variable (G : Instance (Fin n) (Fin m)) (j : ℕ)

private def Tracks (i : ℕ) (w : Work) : Prop :=
  w.1 = j / 2^i ∧ w.2.1 = (GMP.encode G,m) ∧
  ∃ J, Greedy.Snapshot G J w.2.2 ∧ J ⊆ before (candidate m j) i ∧
    (G.Feasible (candidate m j) → J = before (candidate m j) i)

private theorem advance (i : ℕ) (hi : i < m) (w : Work) (hw : Tracks G j i w) :
    Tracks G j (i+1) (run inspect (i,w)).1 ∧ (run inspect (i,w)).2 ≤ 95+28*Time.width n := by
  obtain ⟨bits,env,J,snap,subset,full⟩ := hw
  let p : Fin m := ⟨i,hi⟩
  have fresh : p ∉ J := fun h => Nat.lt_irrefl i (Finset.mem_filter.mp (subset h)).2
  have shift : w.1/2 = j/2^(i+1) := by rw [bits,Nat.div_div_eq_div_mul,pow_succ]
  have hit : w.1%2=1 ↔ p ∈ candidate m j := by simp [bits,candidate,p]
  have grow := added (candidate m j) p
  by_cases active : w.1 % 2 = 1
  · rw [ite_eq_left (hit.mp active)] at grow
    obtain ⟨new,cost⟩ := snap.offer fresh
    simp only [inspect_run,ite_eq_left active,env]
    refine ⟨⟨shift,rfl,Greedy.next G J p,new,?_,?_⟩,?_⟩
    · change _ ⊆ before (candidate m j) (p.val+1)
      rw [grow]
      unfold Greedy.next
      split
      · exact Finset.insert_subset_insert p subset
      exact subset.trans (Finset.subset_insert _ _)
    · intro feasible
      have ok : G.Feasible (insert p J) := by
        rw [full feasible,← grow]
        exact G.feasible_subset feasible (Finset.filter_subset _ _)
      have take := (Driver.Serial.test_iff _ _).mpr ((G.feasible_iff_independent _).mp ok)
      change _ = before (candidate m j) (p.val+1)
      rw [Greedy.next,ite_eq_left take,grow,full feasible]
    dsimp only [p] at cost
    omega
  rw [ite_eq_right (mt hit.mpr active)] at grow
  simp only [inspect_run,ite_eq_right active,env,Cost.ret]
  refine ⟨⟨shift,rfl,J,snap,?_,?_⟩,by omega⟩
  · exact grow.symm ▸ subset
  exact fun ok => (full ok).trans grow.symm

theorem restricted_spec :
    ∃ J : Finset (Fin m), G.Feasible J ∧ (G.Feasible (candidate m j) → J = candidate m j) ∧
      (run restricted (j,GMP.encode G,m)).1 = ((GMP.encode G,m),GMP.mask J) ∧
      (run restricted (j,GMP.encode G,m)).2 ≤ 10+10*n+100*m+28*m*Time.width n := by
  let init : Work := (j,(GMP.encode G,m),(Greedy.start n).1,Array.replicate m false)
  have zero : Tracks G j 0 init := by
    refine ⟨by simp [init],rfl,∅,Greedy.initial G,Finset.empty_subset _,?_⟩
    simp [before]
  obtain ⟨⟨_,env,J,⟨mask,_,state⟩,_,all⟩,cost⟩ :=
    loop_bound (body := fun i w => run inspect (i,w)) (Tracks G j) zero (advance G j)
  have eq : before (candidate m j) m = candidate m j :=
    Finset.filter_true_of_mem fun p _ => p.isLt
  have hn : (GMP.encode G).1 = n := rfl
  have setup := (Greedy.start_spec n).2
  refine ⟨J,state.feasible,fun ok => (all ok).trans eq,?_⟩
  simp only [restricted,run_pipe,run_frame,start_run,run_output,run_loop,
    Transfer.run,ReadView.run,Cost.bind,keep,Cost.alloc,hn]
  dsimp only [init] at env mask
  rw [env,mask]
  refine ⟨rfl,?_⟩
  change (Greedy.start n).2 + (1+3*m) + 1 +
    (Cost.loop m (fun i w => run inspect (i,w)) init).2 + 1 ≤ _
  rw [show 10+10*n+100*m+28*m*Time.width n =
      10+10*n+3*m+m*(95+28*Time.width n+2) by ring]
  omega

end GMP.Enumerate
