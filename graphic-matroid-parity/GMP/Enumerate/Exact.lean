import GMP.Enumerate.Front
import GMP.Screen.Exact

/-!
# Exact price of the bounded continuation

The two final events pay for the caller's assignment and guard on
either result. The accepted count and the strict parent depths are
statistics of the very same trials. They require no extra operations
in the solver.
-/

namespace GMP.Enumerate

open GMP.Execution GMP.Reduction.ArrayCode GMP.Screen

/-- Number of offers among the first i labels of candidate j. -/
def offers (j i : ℕ) : ℕ :=
  ∑ k ∈ Finset.range i, if (j/2^k)%2 = 1 then 1 else 0

private theorem pair_sum (f : ℕ → ℕ) (n : ℕ) :
    ∑ j ∈ Finset.range (n*2), f j =
      ∑ k ∈ Finset.range n, (f (2*k)+f (2*k+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (n+1)*2 = n*2+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,ih,
      Finset.sum_range_succ,show 2*n=n*2 from Nat.mul_comm _ _]
    omega

private theorem low_bit (j i : ℕ) :
    offers j (i+1) = offers (j/2) i + if j%2=1 then 1 else 0 := by
  unfold offers
  rw [Finset.sum_range_succ']
  simp only [pow_succ',← Nat.div_div_eq_div_mul,pow_zero,Nat.div_one]

private theorem siblings (j i : ℕ) :
    offers (2*j) (i+1) + offers (2*j+1) (i+1) = 2*offers j i + 1 := by
  rw [low_bit,low_bit,show 2*j/2 = j by omega,show (2*j+1)/2 = j by omega]
  rw [ite_eq_right (by omega : ¬(2*j)%2=1),ite_eq_left (by omega : (2*j+1)%2=1)]
  omega

/-- Pairing consecutive indices counts the offers for the low bit
and repeats the remaining bits twice. The identity includes m = 0. -/
theorem offers_total (m : ℕ) :
    2 * (∑ j ∈ Finset.range (2^m), offers j m) = m*2^m := by
  induction m with
  | zero => simp [offers]
  | succ m ih =>
    rw [pow_succ,pair_sum]
    simp_rw [siblings]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,ih]
    simp only [Finset.sum_const,Finset.card_range,smul_eq_mul,Nat.mul_one]
    ring

/-- Intermediate state of trial j after i iterations of its label loop. -/
def progress (x : GMP.Input) (m j i : ℕ) : Cost.Run Work :=
  Cost.loop i (fun k w => run inspect (k,w))
    (j,(x,m),(Greedy.start x.1).1,Array.replicate m false)

/-- Every selected pair contributes four endpoint walks, including
rejected offers and all repetitions of an endpoint. -/
def trialDepth (x : GMP.Input) (m j i : ℕ) :=
  ∑ k ∈ Finset.range i, if (j/2^k)%2 = 1 then
    Screen.pairDepth (progress x m j k).1.2.2.1.1 x.1 (readPair x.2 k).1 else 0

/-- Number of true entries of the trial mask. -/
def accepted (x : GMP.Input) (m j : ℕ) :=
  (GMP.decode m (run restricted (j,x,m)).1.2).card

private theorem progress_succ (x : GMP.Input) (m j i : ℕ) :
    progress x m j (i+1) =
      let w := progress x m j i
      let a := if w.1.1%2=1 then Greedy.offer w.1.2.1.1.2 i w.1.2.2 else Cost.ret w.1.2.2
      ((w.1.1/2,w.1.2.1,a.1),w.2+(a.2+6)+2) := by
  simp only [progress,Cost.loop_succ,inspect_run]

private theorem offers_succ (j i : ℕ) :
    offers j (i+1) = offers j i + if (j/2^i)%2=1 then 1 else 0 :=
  Finset.sum_range_succ _ _

private theorem depth_succ (x : GMP.Input) (m j i : ℕ) :
    trialDepth x m j (i+1) = trialDepth x m j i + if (j/2^i)%2=1 then
      Screen.pairDepth (progress x m j i).1.2.2.1.1 x.1 (readPair x.2 i).1 else 0 :=
  Finset.sum_range_succ _ _

variable {n m : ℕ} (G : Instance (Fin n) (Fin m)) (j : ℕ)

private theorem paid (i : ℕ) (hi : i ≤ m) :
    let w := progress (GMP.encode G) m j i
    w.1.1 = j/2^i ∧ w.1.2.1 = (GMP.encode G,m) ∧
    ∃ J : Finset (Fin m), Greedy.Snapshot G J w.1.2.2 ∧
      (∀ p ∈ J, p.val < i) ∧
      w.2 = 1+8*i+82*offers j i+31*J.card+7*trialDepth (GMP.encode G) m j i := by
  induction i with
  | zero =>
    refine ⟨by simp [progress],rfl,∅,Greedy.initial G,by simp,?_⟩
    simp [progress,offers,trialDepth]
  | succ i ih =>
    obtain ⟨bits,env,J,prior,early,price⟩ := ih (by omega)
    let p : Fin m := ⟨i,hi⟩
    have fresh : p ∉ J := fun h => Nat.lt_irrefl i (early p h)
    have shift : (j/2^i)/2 = j/2^(i+1) := by rw [Nat.div_div_eq_div_mul,pow_succ]
    simp only [progress_succ,bits,env,offers_succ,depth_succ]
    refine ⟨shift,trivial,?_⟩
    by_cases hit : (j/2^i)%2=1
    · simp only [ite_eq_left hit]
      refine ⟨Greedy.next G J p,(prior.offer fresh).1,?_,?_⟩
      · intro q h
        have sub : Greedy.next G J p ⊆ insert p J := by
          unfold Greedy.next
          split
          · exact Finset.Subset.refl _
          exact Finset.subset_insert _ _
        rcases Finset.mem_insert.mp (sub h) with rfl|old
        · exact Nat.lt_succ_self _
        exact Nat.lt_succ_of_lt (early q old)
      have read : readPair (GMP.encode G).2 i = (raw G p,18) := readPair_eq G p
      have charge := Screen.offer_cost prior fresh
      have hn : (GMP.encode G).1 = n := rfl
      simp only [read,hn]
      dsimp only [p] at charge ⊢
      omega
    simp only [ite_eq_right hit,Cost.ret]
    exact ⟨J,prior,fun q h => Nat.lt_succ_of_lt (early q h),by omega⟩

private theorem restricted_price :
    ∃ J : Finset (Fin m),
      (run restricted (j,GMP.encode G,m)).1 = ((GMP.encode G,m),GMP.mask J) ∧
      (run restricted (j,GMP.encode G,m)).2 =
        10+10*n+11*m+82*offers j m+31*J.card+7*trialDepth (GMP.encode G) m j m := by
  obtain ⟨_,env,J,⟨mask,_⟩,_,price⟩ := paid G j m le_rfl
  have hn : (GMP.encode G).1 = n := rfl
  refine ⟨J,?_⟩
  simp only [restricted,run_pipe,run_frame,start_run,run_output,run_loop,
    Transfer.run,ReadView.run,Cost.bind,keep,Cost.alloc,hn]
  simp only [progress,hn] at env mask price
  rw [env,mask]
  refine ⟨rfl,?_⟩
  rw [price,Screen.init_price]
  omega

private theorem count_price (x : GMP.Input) (J : Finset (Fin m)) :
    (run count (((x,GMP.mask J),m),0)).2 = 1+5*m+2*J.card := by
  have sz : val (.size (.snd .arg)) (x,GMP.mask J) = (m,1) := by
    change ((GMP.mask J).size,1) = _
    rw [GMP.size_mask]
  have h := Screen.check_price x J
  simp only [Screen.check,run_bind,run_input,run_pipe,Cost.bind,sz,Transfer.run,
    ReadView.run,number,test_run,run_value,Cost.ret] at h
  omega

/-- One trial includes a comparison with the incumbent and the two
events of the outer loop. -/
def bill (x : GMP.Input) (m j : ℕ) :=
  17+10*x.1+16*m+82*offers j m+33*accepted x m j+7*trialDepth x m j m

theorem trial_price :
    (run score (j,GMP.encode G,m)).2+5 = bill (GMP.encode G) m j := by
  obtain ⟨J,out,fee⟩ := restricted_price G j
  have hn : (GMP.encode G).1 = n := rfl
  simp only [score,run_pipe,Cost.bind,run_input,run_output,bill,accepted,out,decode_mask,hn]
  change (run restricted (j,GMP.encode G,m)).2 +
    (run count ((((GMP.encode G),GMP.mask J),m),0)).2 + 1 + 5 = _
  rw [count_price,fee]
  omega

private theorem loop_price {A : Type} (P : A → Prop) (x : A) (start : P x)
    (step : ℕ → A → Cost.Run A) (charge : ℕ → ℕ)
    (next : ∀ i s, P s → P (step i s).1 ∧ (step i s).2+2 = charge i)
    (t : ℕ) :
    (Cost.loop t step x).2 = 1 + ∑ i ∈ Finset.range t, charge i := by
  suffices P (Cost.loop t step x).1 ∧
      (Cost.loop t step x).2 = 1 + ∑ i ∈ Finset.range t, charge i from this.2
  induction t with
  | zero => exact ⟨start,by simp⟩
  | succ t ih =>
    obtain ⟨ready,paid⟩ := next t _ ih.1
    rw [Cost.loop_succ,Finset.sum_range_succ]
    exact ⟨ready,by dsimp only; omega⟩

private theorem round_price (s : ℕ × Holding) (env : s.2.2 = (GMP.encode G,m)) :
    (run contestStep (j,s)).1.2.2 = (GMP.encode G,m) ∧
    (run contestStep (j,s)).2 + 2 = bill (GMP.encode G) m j := by
  obtain ⟨J,_,_,out,_⟩ := score_spec G j
  have fee := trial_price G j
  simp only [contestStep_run,revisit_run,env,out]
  split <;> exact ⟨rfl,fee⟩

theorem winner_price :
    let z : ℕ × Holding := (2^m,(Array.replicate m false,0),GMP.encode G,m)
    (run winner z).2 = 1 + ∑ j ∈ Finset.range (2^m), bill (GMP.encode G) m j := by
  simp only [winner,run_output,run_loop,ReadView.run]
  exact loop_price (fun s : ℕ × Holding => s.2.2 = (GMP.encode G,m))
    (2^m,(Array.replicate m false,0),GMP.encode G,m) rfl
    (fun i s => run contestStep (i,s)) (bill (GMP.encode G) m) (round_price G) (2^m)

/-- Sum of the trial cardinalities before winner selection. -/
def acceptedSum (x : GMP.Input) (m : ℕ) :=
  ∑ j ∈ Finset.range (2^m), accepted x m j

/-- Number of strict links followed in the entire enumeration. -/
def depthSum (x : GMP.Input) (m : ℕ) :=
  ∑ j ∈ Finset.range (2^m), trialDepth x m j m

private theorem total_bill (x : GMP.Input) (m : ℕ) :
    ∑ j ∈ Finset.range (2^m), bill x m j =
      2^m*(17+10*x.1+57*m)+33*acceptedSum x m+7*depthSum x m := by
  have pairs : 82*(∑ j ∈ Finset.range (2^m), offers j m) = 41*(m*2^m) := by
    rw [← offers_total]
    ring
  simp only [bill,acceptedSum,depthSum,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_range,smul_eq_mul]
  rw [pairs]
  ring

/-- Full price on success, including the caller's assignment and guard. -/
theorem hit_price (L : ℕ) (h : m ≤ L) :
    ((front L).eval (GMP.encode G)).2.length + 2 =
      13+7*m+2^m*(17+10*n+57*m)+33*acceptedSum (GMP.encode G) m+
        7*depthSum (GMP.encode G) m := by
  have paid := winner_price G
  have hn : (GMP.encode G).1 = n := rfl
  change (run (front L) (GMP.encode G)).2 + 2 = _
  simp only [front_run,ite_eq_left h,search,run_pipe,Cost.bind,launch_run,
    run_output,paid,total_bill,hn]
  omega

/-- No trial is run on a miss. -/
theorem miss_price (L : ℕ) (h : L < m) :
    ((front L).eval (GMP.encode G)).2.length + 2 = 9+3*m := by
  change (run (front L) (GMP.encode G)).2 + 2 = _
  simp only [front_run,ite_eq_right (Nat.not_le.mpr h)]
  omega

/-- The cutoff test is part of the same execution on either outcome. -/
theorem exact_price (L : ℕ) :
    ((front L).eval (GMP.encode G)).2.length + 2 =
      if m ≤ L then
        13+7*m+2^m*(17+10*n+57*m)+33*acceptedSum (GMP.encode G) m+
          7*depthSum (GMP.encode G) m
      else 9+3*m := by
  by_cases h : m ≤ L
  · exact (hit_price G L h).trans (ite_eq_left h).symm
  exact (miss_price G L (Nat.lt_of_not_ge h)).trans (ite_eq_right h).symm

end GMP.Enumerate
