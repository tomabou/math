import GMP.Screen.Dispatch

/-!
# Exact cost of the four walks before a greedy trial

Each strict parent link consumes seven events. The final visit to the
root costs six and obtaining the length of the parent array costs two.
A successful trial spends another 31 events to commit both links and
mark the selected label.
-/

namespace GMP.Screen

open GMP.Cost GMP.Reduction.ArrayCode GMP.Greedy

/-- Number of strict parent links, with the same fuel as the search. -/
def depth (a : Array ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f+1, v => if load a v = v then 0 else depth a f (load a v) + 1

/-- Exhausting fuel without encountering a root costs seven per
iteration and one final guard. The inequality rules this case out. -/
private theorem walk_cost (a : Array ℕ) (f i v : ℕ)
    (h : (untilFrom (Greedy.seek a) f i v).2 ≤ 7*f) :
    (untilFrom (Greedy.seek a) f i v).2 = 6 + 7*depth a f v := by
  induction f generalizing i v with
  | zero => simp [untilFrom] at h
  | succ f ih =>
    simp only [untilFrom,seek_eq,depth] at h ⊢
    by_cases eq : load a v = v
    · simp [eq]
    simp only [eq,decide_false,Bool.false_eq_true,ite_false] at h ⊢
    have cost := ih (i+1) (load a v) (by omega)
    omega

variable {n m : ℕ} {c : Color n} {d : Cells}

theorem root_cost (h : Valid c d) (v : Fin n) :
    (Greedy.root d.1 v.val).2 = 8 + 7*depth d.1 n v.val := by
  have hn : n ≠ 0 := v.pos.ne'
  have f := Nat.log_lt_self 2 hn
  have room : Nat.log 2 n + 1 ≤ n := f
  have short : n < 2^(Nat.log 2 n + 1) * weight d v :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans_le
      (Nat.le_mul_of_pos_right _ (h.positive v))
  have bound := (h.climb _ n 0 v room short).2.trans (Nat.mul_le_mul_left 7 room)
  simp only [Greedy.root,Cost.bind,size,h.space,repeatUntil,walk_cost _ _ _ _ bound]
  omega

def pairDepth (a : Array ℕ) (n : ℕ) (p : Pair) :=
  depth a n p.1.1 + depth a n p.1.2 + depth a n p.2.1 + depth a n p.2.2

theorem locate_cost (h : Valid c d) (e f : Greedy.Endpoints n) :
    (Greedy.locate d.1 (pairIndex (e,f))).2 =
      38 + 7*pairDepth d.1 n (pairIndex (e,f)) := by
  simp only [Greedy.locate,side,pairDepth,pairIndex,edgeIndex,Cost.bind,ret,
    root_cost h e.1,root_cost h e.2,root_cost h f.1,root_cost h f.2]
  omega

variable {G : Instance (Fin n) (Fin m)} {J : Finset (Fin m)} {p : Fin m}
  {s : Working}

private theorem attempt_cost (h : Greedy.State G J c s.1) (fresh : p ∉ J) :
    (Greedy.attempt p.val s (Greedy.trial G s.1 c p)).2 + 31*J.card =
      10 + 31*(Greedy.next G J p).card := by
  have test : Driver.Serial.test G.matrix (insert p J) = true ↔
      (passes (Greedy.trial G s.1 c p)).1 = true :=
    (Driver.Serial.test_iff _ _).trans
      ((G.feasible_iff_independent _).symm.trans (h.accepts fresh).symm)
  rw [Greedy.next,Greedy.attempt,Cost.branch,passes_cost]
  by_cases yes : (passes (Greedy.trial G s.1 c p)).1 = true
  · rw [ite_eq_left (test.mpr yes),ite_eq_left yes,Finset.card_insert_of_notMem fresh]
    simp only [Greedy.accept,Cost.bind,Cost.write,ret,Greedy.trial,commit_eq]
    omega
  rw [ite_eq_right (mt test.mp yes),ite_eq_right yes]
  rfl

theorem offer_cost (h : Snapshot G J s) (fresh : p ∉ J) :
    (Greedy.offer (GMP.encode G).2 p.val s).2 + 31*J.card =
      82 + 7*pairDepth s.1.1 n (raw G p) + 31*(Greedy.next G J p).card := by
  obtain ⟨_,c,st⟩ := h
  have a := attempt_cost st fresh
  have b := locate_cost st.valid (G.edge (p,false)) (G.edge (p,true))
  have first := (st.valid.locate_spec (G.edge (p,false)) (G.edge (p,true))).1
  simp only [Greedy.offer,Cost.bind,readPair_eq,raw,first,plan_eq,b]
  unfold Greedy.trial at a
  omega

end GMP.Screen

/-!
# Summing the actual scalar charges

The statistic `totalDepth` inspects the parent array just before each
trial. It is used only to describe the run. No extra walk is performed
by the algorithm.
-/

namespace GMP.Screen

open GMP.Cost GMP.Reduction.ArrayCode GMP.Execution

/-- Intermediate state and event count after i trials. -/
def prefixRun (x : GMP.Input) (m i : ℕ) : Run State :=
  Cost.loop i (fun j w => run step (j,w))
    ((x,m),(Greedy.start x.1).1,Array.replicate m false)

/-- Sum of the four endpoint depths for each of the first i pairs
in reverse order. A repeated endpoint contributes at every visit. -/
def totalDepth (x : GMP.Input) (m i : ℕ) :=
  ∑ j ∈ Finset.range i,
    pairDepth (prefixRun x m j).1.2.1.1 x.1 (readPair x.2 (m-(j+1))).1

private theorem next_run (x : GMP.Input) (m i : ℕ) :
    prefixRun x m (i+1) =
      let w := prefixRun x m i
      let z := Greedy.offer w.1.1.1.2 (w.1.1.2-(i+1)) w.1.2
      ((w.1.1,z.1),w.2+(z.2+4)+2) := by
  simp only [prefixRun,loop_succ,step_run]

private theorem tab_price (n : ℕ) (a : Array ℕ) :
    (Cost.loop n (tabStep ret) a).2 = 1+4*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [loop_succ,ih,tabStep,Cost.bind,ret,Cost.write]
    omega

theorem init_price (n : ℕ) : (Greedy.start n).2 = 6+10*n := by
  simp only [Greedy.start,Cost.bind,tabulate,Cost.alloc,tab_price,ret]
  omega

variable {n m : ℕ} (G : Instance (Fin n) (Fin m))

private theorem price_step {a b i q r d t : ℕ} (u : a = 1+88*i+31*q+7*d)
    (v : b + 31*q = 82 + 7*t + 31*r) :
    a+(b+4)+2 = 1+88*(i+1)+31*r+7*(d+t) := by omega

theorem running (i : ℕ) (hi : i ≤ m) :
    let w := prefixRun (GMP.encode G) m i
    w.1.1 = (GMP.encode G,m) ∧
    ∃ J : Finset (Fin m), Greedy.Snapshot G J w.1.2 ∧
      (∀ j ∈ J, m-i ≤ j.val) ∧
      w.2 = 1+88*i+31*J.card+7*totalDepth (GMP.encode G) m i := by
  induction i with
  | zero =>
    refine ⟨rfl,∅,Greedy.initial G,by simp,?_⟩
    simp only [totalDepth,Finset.range_zero,Finset.sum_empty,Finset.card_empty]
    rfl
  | succ i ih =>
    obtain ⟨env,J,prior,small,price⟩ := ih (by omega)
    let p : Fin m := ⟨m-(i+1),by omega⟩
    have fresh : p ∉ J := by
      intro h
      have u := small p h
      dsimp [p] at u
      omega
    have next := (prior.offer fresh).1
    have charge := offer_cost prior fresh
    simp only [next_run,env]
    refine ⟨trivial,Greedy.next G J p,next,?_,?_⟩
    · intro j hj
      have sub : Greedy.next G J p ⊆ insert p J := by
        unfold Greedy.next
        split
        · exact Finset.Subset.refl _
        exact Finset.subset_insert _ _
      rcases Finset.mem_insert.mp (sub hj) with rfl|old
      · exact le_rfl
      exact (Nat.sub_le_sub_left (Nat.le_succ i) m).trans (small j old)
    have read : readPair (GMP.encode G).2 (m-(i+1)) = (raw G p,18) :=
      readPair_eq G p
    rw [totalDepth,Finset.sum_range_succ,read]
    exact price_step price charge

theorem scan_price :
    ∃ J : Finset (Fin m), (run scan (GMP.encode G)).1 = (GMP.encode G,GMP.mask J) ∧
      (run scan (GMP.encode G)).2 =
        14+10*n+91*m+31*J.card+7*totalDepth (GMP.encode G) m m := by
  obtain ⟨same,J,⟨bits,_⟩,_,price⟩ := running G m le_rfl
  have hn : (GMP.encode G).1 = n := rfl
  have size : numPairs (GMP.encode G).2 = (m,3) := numPairs_encode G
  refine ⟨J,?_⟩
  simp only [scan,run_bind,pairs_run,size,run_output,Transfer.run,sweep,run_pipe,
    start_run,Cost.bind,keep,ReadView.run,Cost.alloc,hn,run_loop]
  simp only [prefixRun,hn] at same bits price
  rw [same,bits]
  refine ⟨rfl,?_⟩
  rw [price,init_price]
  omega

theorem check_price (x : GMP.Input) (J : Finset (Fin m)) :
    (run check (x,GMP.mask J)).2 = 14+5*m+2*J.card := by
  let z := ((x,GMP.mask J),m)
  have exact_count (i : ℕ) (hi : i ≤ m) :
      Cost.loop i (fun j w => run countStep (j,w)) (z,0) =
      ((z,(before J i).card),1+5*i+2*(before J i).card) := by
    induction i with
    | zero =>
      have e : before J 0 = ∅ := by simp [before]
      rw [e,Finset.card_empty]
      rfl
    | succ i ih =>
      rw [loop_succ,ih (by omega)]
      simp only [count_step,z,bump J i hi]
      split <;> exact Prod.ext rfl (by dsimp only; omega)
  have e : before J m = J := Finset.filter_true_of_mem fun j _ => j.isLt
  have u := exact_count m le_rfl
  rw [e] at u
  have sz : val (.size (.snd .arg)) (x,GMP.mask J) = (m,1) := by
    change ((GMP.mask J).size,1) = _
    rw [GMP.size_mask]
  simp only [check,run_bind,run_input,run_pipe,Cost.bind,sz,Transfer.run,ReadView.run,number,
    test_run,run_value,Cost.ret,count,run_loop]
  dsimp only [z] at u
  rw [u]
  omega

/-! ## The event count through dispatch, on either outcome -/

/-- The returned mask determines q. The sum D counts all strict
parent links traversed, including rejected trials. The final assignment
and guard are included whether or not the solver needs to continue. -/
theorem exact_price :
    let x := GMP.encode G
    let z := front.eval x
    let q := (decode m z.1.1.2).card
    z.2.length + 2 = 31 + 10*n + 96*m + 33*q + 7*totalDepth x m m := by
  obtain ⟨J,v,scanCost⟩ := scan_price G
  obtain ⟨cert,_⟩ := check_run (GMP.encode G) J
  have checkCost := check_price (GMP.encode G) J
  change (run front (GMP.encode G)).2 + 2 =
    31 + 10*n + 96*m + 33*(decode m (run front (GMP.encode G)).1.1.2).card +
      7*totalDepth (GMP.encode G) m m
  simp only [front,run_pipe,Cost.bind,v,cert,decode_mask,scanCost,checkCost]
  omega

/-- For a hit this gives the entire event count of the compiled program. -/
theorem observed_price {z : Log (Array Bool)} (hit : probe (GMP.encode G) = some z) :
    z.2.length = 31 + 10*n + 96*m + 33*(decode m z.1).card +
      7*totalDepth (GMP.encode G) m m := by
  have observed (a : Log (Answer × Bool)) (e : observe a = some z)
      (paid : a.2.length + 2 = 31 + 10*n + 96*m + 33*(decode m a.1.1.2).card +
        7*totalDepth (GMP.encode G) m m) :
      z.2.length = 31 + 10*n + 96*m + 33*(decode m z.1).card +
        7*totalDepth (GMP.encode G) m m := by
    simp only [observe] at e
    split at e
    · obtain rfl := Option.some.inj e
      simp only [List.length_append,List.length_cons,List.length_nil]
      exact paid
    contradiction
  exact observed (front.eval (GMP.encode G)) hit (exact_price G)

end GMP.Screen
