import GMP.Screen.Verify
import GMP.Reduction.Array
import GMP.Shortcut.Full

/-!
# Where the second J3 cap changes a batch

Four disjoint stars have six leaves each. Label the consecutive
two-spoke pairs 2,4,1,3,5 in each block, where j denotes the pair on
leaves j and j+1. A final two-spoke star supplies three further active
vertices. The length-five phase is in the third regime on 31 vertices.
See Tests/Quota.lean for the evaluation of the two caps.
-/

namespace GMP.FourStars

open Finset Instance

def data : Array ℕ := #[
  0,2,0,3, 0,4,0,5, 0,1,0,2, 0,3,0,4, 0,5,0,6,
  7,9,7,10, 7,11,7,12, 7,8,7,9, 7,10,7,11, 7,12,7,13,
  14,16,14,17, 14,18,14,19, 14,15,14,16, 14,17,14,18, 14,19,14,20,
  21,23,21,24, 21,25,21,26, 21,22,21,23, 21,24,21,25, 21,26,21,27,
  28,29,28,30]

def G := Endpoints.graph (by decide : Endpoints.Valid 31 21 data)

abbrev Labels := Finset (Fin 21)
abbrev Place := Fin 21 × Bool

/-- After r swaps, use the three odd pairs in the first r blocks.
All other blocks use the two even pairs. -/
def stage (r : Fin 5) : Labels :=
  univ.filter fun j => j = 20 ∨
    (if j.val / 5 < r.val then 2 ≤ j.val % 5 else j.val % 5 < 2)

def changes (A B : Labels) := (A \ B).card + (B \ A).card

def slot (i : Fin 4) (j : Fin 5) : Fin 21 := ⟨5*i.val + j.val,by omega⟩

private def score (S : Labels) (j : Fin 21) : ℕ := if j ∈ S then 1 else 0

private def count (S : Labels) (i : Fin 4) :=
  score S (slot i 0) + (score S (slot i 1) + (score S (slot i 2) +
    (score S (slot i 3) + score S (slot i 4))))

private theorem total (S : Labels) : S.card = (∑ i, count S i) + score S 20 := by
  have eq : S.card = ∑ j, score S j := by simp [score,sum_ite_mem]
  rw [eq]
  simp only [count,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,add_assoc]
  rfl

variable {T : Labels}

/-- A feasible selection cannot use a spoke twice. -/
private theorem exclusive (h : G.Feasible T) (i j : Fin 21) (a b : Bool)
    (ne : i ≠ j) (same : G.edge (i,a) = G.edge (j,b)) :
    score T i + score T j ≤ 1 := by
  have equal : G.incidence (i,a) = G.incidence (j,b) := by
    funext v
    simp only [incidence,endsAt,same]
  have conflict (hi : i ∈ T) (hj : j ∈ T) : False :=
    ne (congrArg Prod.fst ((G.independent_of_forest h).injOn
      (mem_positions.mpr hi) (mem_positions.mpr hj) equal))
  unfold score
  split_ifs <;> first | decide | exact (conflict ‹_› ‹_›).elim

private theorem perBlock (h : G.Feasible T) (i : Fin 4) :
    2*count T i + score T (slot i 0) + score T (slot i 1) ≤ 6 := by
  have ac : ∀ k, slot k 0 ≠ slot k 2 ∧
      G.edge (slot k 0,false) = G.edge (slot k 2,true) := by decide
  have hac := exclusive h _ _ false true (ac i).1 (ac i).2
  have ad : ∀ k, slot k 0 ≠ slot k 3 ∧
      G.edge (slot k 0,true) = G.edge (slot k 3,false) := by decide
  have had := exclusive h _ _ true false (ad i).1 (ad i).2
  have bd : ∀ k, slot k 1 ≠ slot k 3 ∧
      G.edge (slot k 1,false) = G.edge (slot k 3,true) := by decide
  have hbd := exclusive h _ _ false true (bd i).1 (bd i).2
  have be : ∀ k, slot k 1 ≠ slot k 4 ∧
      G.edge (slot k 1,true) = G.edge (slot k 4,false) := by decide
  have hbe := exclusive h _ _ true false (be i).1 (be i).2
  unfold count
  omega

private theorem one (S : Labels) (i) : score S i ≤ 1 := by
  unfold score
  split <;> decide

private theorem removed (S T : Labels) (i) (h : i ∈ S) :
    score (S \ T) i + score T i = 1 := by
  by_cases e : i ∈ T <;> simp [score,h,e]

private theorem drops (h : G.Feasible T) (r : Fin 5) (i : Fin 4) :
    2*count T i ≤ 2*count (stage r) i + count (stage r \ T) i := by
  have limit := perBlock h i
  have state : ∀ (u : Fin 5) (k : Fin 4),
      count (stage u) k = 3 ∨ (count (stage u) k = 2 ∧
        slot k 0 ∈ stage u ∧ slot k 1 ∈ stage u) := by decide
  rcases state r i with done | ⟨two,left,right⟩
  · omega
  have first := removed (stage r) T _ left
  have second := removed (stage r) T _ right
  unfold count
  unfold count at two limit
  omega

/-- Every extra pair forces two deletions, even on a simultaneous gain. -/
theorem displacement (h : G.Feasible T) (r : Fin 5) :
    5*T.card ≤ 5*(stage r).card + changes (stage r) T := by
  have sum : (∑ i, 2*count T i) ≤
      ∑ i, (2*count (stage r) i + count (stage r \ T) i) :=
    sum_le_sum fun i _ => drops h r i
  rw [sum_add_distrib,← mul_sum,← mul_sum] at sum
  have endpair : ∀ u, score (stage u) 20 = 1 := by decide
  have a := card_sdiff_add_card_inter (stage r) T
  have b := card_sdiff_add_card_inter T (stage r)
  rw [inter_comm] at b
  have top := one T 20
  have base := endpair r
  have t := total T
  have s := total (stage r)
  have d := total (stage r \ T)
  unfold changes
  omega

theorem feasible (r : Fin 5) : G.Feasible (stage r) := by
  have leaf : ∀ (u : Fin 5) (e f : Place),
      e.1 ∈ stage u → f.1 ∈ stage u →
      G.endsAt f (G.edge e).2 = if f = e then 1 else 0 := by decide
  intro S sub ne
  obtain ⟨e,mem⟩ := ne
  refine ⟨(G.edge e).2,?_⟩
  have eq (f) (hf : f ∈ S) := leaf r e f (mem_positions.mp (sub mem))
    (mem_positions.mp (sub hf))
  rw [degree,sum_congr rfl eq]
  simp [mem]

theorem sizes : ∀ r : Fin 5, (stage r).card = 9 + r.val := by decide

theorem optimum : G.Maximum (stage 4) := by
  refine ⟨feasible 4,?_⟩
  intro T good
  have upper : ∀ i, count T i ≤ 3 := by
    intro i
    have := perBlock good i
    omega
  have cap : (∑ i, count T i) ≤ ∑ _ : Fin 4, (3:ℕ) :=
    sum_le_sum fun i _ => upper i
  rw [total T,sizes]
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at cap
  have := one T 20
  change _ ≤ 9 + 4
  omega

/-- Equality in the four block bounds excludes every even pair.
Thus the reverse scan has already found the only optimum. -/
theorem unique (h : G.Maximum T) : T = stage 4 := by
  have size := h.2 _ (feasible 4)
  have full : T.card = 13 := (Nat.le_antisymm (optimum.2 _ h.1) size).trans (by decide)
  have upper (i : Fin 4) : count T i ≤ 3 := by
    have := perBlock h.1 i
    omega
  have cap : (∑ i, count T i) ≤ ∑ _ : Fin 4, (3:ℕ) :=
    sum_le_sum fun i _ => upper i
  have eq : (∑ i, count T i) = ∑ _ : Fin 4, (3:ℕ) := by
    refine le_antisymm cap ?_
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    have top := one T 20
    have bookkeeping := total T
    omega
  have out (i : Fin 4) : score T (slot i 0) = 0 ∧ score T (slot i 1) = 0 := by
    have hit := (sum_eq_sum_iff_of_le (fun j _ => upper j)).mp eq i (mem_univ _)
    have := perBlock h.1 i
    omega
  have cover : ∀ j, j ∈ stage 4 ∨ ∃ i, j = slot i 0 ∨ j = slot i 1 := by decide
  refine eq_of_subset_of_card_le ?_ size
  intro j hj
  have one : score T j = 1 := by simp [score, hj]
  rcases cover j with selected | ⟨i,rfl | rfl⟩
  · exact selected
  · exact False.elim (Nat.zero_ne_one ((out i).1.symm.trans one))
  · exact False.elim (Nat.zero_ne_one ((out i).2.symm.trans one))

#print axioms unique

/-- The distance is exactly five at all four gains. -/
theorem shortest (k : Fin 4) :
    let J := stage k.castSucc
    let U := stage k.succ
    G.Feasible J ∧ G.Feasible U ∧ U.card = J.card + 1 ∧ changes J U = 5 ∧
    ∀ T, G.Feasible T → J.card < T.card → 5 ≤ changes J T := by
  have eq : ∀ i : Fin 4, changes (stage i.castSucc) (stage i.succ) = 5 := by decide
  dsimp only
  refine ⟨feasible _,feasible _,?_,eq k,?_⟩
  · rw [sizes,sizes]
    simp [Nat.add_assoc]
  intro T good more
  have := displacement good k.castSucc
  omega

/-- Four disjoint improvements can reach the maximum. -/
theorem endpoints : G.Feasible (stage 0) ∧ G.Maximum (stage 4) ∧
    (stage 0).card = 9 ∧ (stage 4).card = 13 ∧ changes (stage 0) (stage 4) = 20 :=
  ⟨feasible 0,optimum,by decide,by decide,by decide⟩

#print axioms shortest
#print axioms endpoints

-- No simplification changes any vertex, pair or orientation.
#guard (Reduction.ArrayCode.compress (31,data)).1.2 == (31,data)
#guard (Greedy.run (31,data)).1 == mask (stage 0)
#guard (Screen.front.eval (31,data)).1 == (((31,data),mask (stage 4)),false)

/-! ## The two actual greedy scans

Each skipped label repeats a spoke of a label already chosen. This
allows the induction to use only the two feasible target sets and a
single earlier witness at each rejection.
-/

section Orders

open GMP.Screen GMP.Execution GMP.Reduction.ArrayCode

variable {n m : ℕ} {A : Instance (Fin n) (Fin m)} {J : Finset (Fin m)}

private theorem step_by_rank (ok : A.Feasible J) (rank : Fin m → ℕ)
    (inj : Function.Injective rank)
    (blocked : ∀ p ∉ J, ∃ q ∈ J, rank q < rank p ∧
      ∃ a b, A.edge (p,a) = A.edge (q,b)) (p : Fin m) :
    Greedy.next A (J.filter fun q => rank q < rank p) p =
      J.filter fun q => rank q < rank p+1 := by
  let S := J.filter fun q => rank q < rank p
  have test : Driver.Serial.test A.matrix (insert p S) = true ↔
      A.Feasible (insert p S) :=
    (Driver.Serial.test_iff _ _).trans (A.feasible_iff_independent _).symm
  by_cases hp : p ∈ J
  · have yes := A.feasible_subset ok (insert_subset hp (filter_subset _ J) : insert p S ⊆ J)
    rw [Greedy.next,ite_eq_left (test.mpr yes)]
    ext q
    simp only [mem_insert,mem_filter]
    by_cases eq : q = p
    · subst q
      simp [hp]
    have ne : rank q ≠ rank p := fun h => eq (inj h)
    rw [or_iff_right eq]
    exact and_congr_right fun _ => by omega
  have fail : ¬ A.Feasible (insert p S) := by
    intro good
    obtain ⟨q,hq,early,a,b,same⟩ := blocked p hp
    have dup : A.incidence (p,a) = A.incidence (q,b) := by
      funext v
      simp only [incidence,endsAt,same]
    have seen : q ∈ insert p S := mem_insert_of_mem (mem_filter.mpr ⟨hq,early⟩)
    have id := (A.independent_of_forest good).injOn
      (mem_positions.mpr (mem_insert_self _ _)) (mem_positions.mpr seen) dup
    have eq : q = p := (congrArg Prod.fst id).symm
    exact hp (eq ▸ hq)
  rw [Greedy.next,ite_eq_right (mt test.mp fail)]
  ext q
  simp only [mem_filter]
  refine and_congr_right fun hq => ?_
  have ne : rank q ≠ rank p := fun h => hp (inj h ▸ hq)
  omega

private theorem forward_by (ok : A.Feasible J)
    (blocked : ∀ p ∉ J, ∃ q ∈ J, q.val < p.val ∧
      ∃ a b, A.edge (p,a) = A.edge (q,b)) :
    (Greedy.run (GMP.encode A)).1 = GMP.mask J := by
  have seen (i : ℕ) (hi : i ≤ m) :
      Greedy.through A i = J.filter fun q => q.val < i := by
    induction i with
    | zero => simp [Greedy.through,Driver.greedy]
    | succ i ih =>
      rw [Greedy.through_step A hi,ih (by omega)]
      exact step_by_rank ok Fin.val (fun _ _ => Fin.ext) blocked ⟨i,hi⟩
  have final := seen m le_rfl
  have all : (J.filter fun q => q.val < m) = J := filter_true_of_mem fun q _ => q.isLt
  rw [Greedy.through_end,all] at final
  exact (Greedy.run_spec A).1.trans (congrArg GMP.mask final)

private theorem projected {X Y : Type} (p : P X Y) (x : X) :
    (p.eval x).1 = (run p x).1 := rfl

private theorem backward_by (ok : A.Feasible J)
    (blocked : ∀ p ∉ J, ∃ q ∈ J, p.val < q.val ∧
      ∃ a b, A.edge (p,a) = A.edge (q,b)) :
    (Screen.front.eval (GMP.encode A)).1 =
      ((GMP.encode A,GMP.mask J),Screen.full n m J.card) := by
  let rank (p : Fin m) := m - (p.val+1)
  have inj : Function.Injective rank := by
    intro p q eq
    unfold rank at eq
    exact Fin.ext (by omega)
  have prior : ∀ p ∉ J, ∃ q ∈ J, rank q < rank p ∧ ∃ a b, A.edge (p,a) = A.edge (q,b) := by
    intro p hp
    obtain ⟨q,hq,lt,dup⟩ := blocked p hp
    exact ⟨q,hq,by unfold rank; omega,dup⟩
  let seen (i : ℕ) := J.filter fun p => rank p < i
  have empty : seen 0 = ∅ := by simp [seen]
  have last : seen m = J := filter_true_of_mem fun p _ => by unfold rank; omega
  let init : State := ((GMP.encode A,m),(Greedy.start n).1,Array.replicate m false)
  let good (i : ℕ) (w : State) := w.1 = (GMP.encode A,m) ∧ Greedy.Snapshot A (seen i) w.2
  have zero : good 0 init := ⟨rfl,by rw [empty]; exact Greedy.initial A⟩
  have adv (i : ℕ) (hi : i < m) (w : State) (hw : good i w) :
      good (i+1) (run Screen.step (i,w)).1 ∧
        (run Screen.step (i,w)).2 ≤ 93+28*Time.width n := by
    obtain ⟨same,snap⟩ := hw
    let p : Fin m := ⟨m-(i+1),by omega⟩
    have pos : rank p = i := by dsimp only [rank,p]; omega
    have fresh : p ∉ seen i := fun h => Nat.lt_irrefl i (pos ▸ (mem_filter.mp h).2)
    obtain ⟨next,cost⟩ := snap.offer fresh
    have update := step_by_rank ok rank inj prior p
    rw [pos] at update
    rw [show Greedy.next A (seen i) p = seen (i+1) from update] at next
    simp only [step_run,same]
    refine ⟨⟨rfl,next⟩,?_⟩
    dsimp only [p] at cost
    omega
  obtain ⟨⟨same,bits,_⟩,_⟩ :=
    loop_bound (body := fun i z => run Screen.step (i,z)) good zero adv
  have hn : (GMP.encode A).1 = n := rfl
  have size : numPairs (GMP.encode A).2 = (m,3) := numPairs_encode A
  have mask : (run scan (GMP.encode A)).1 = (GMP.encode A,GMP.mask J) := by
    simp only [scan,run_bind,pairs_run,size,run_output,Transfer.run,sweep,run_pipe,
      start_run,Cost.bind,keep,ReadView.run,Cost.alloc,hn,run_loop]
    dsimp only [init] at same bits
    rw [same,bits,last]
  obtain ⟨cert,_⟩ := check_run (GMP.encode A) J
  rw [hn] at cert
  refine (projected Screen.front (GMP.encode A)).trans ?_
  simp only [Screen.front,run_pipe,Cost.bind,mask,cert]

/-- Increasing labels give the initial nine-pair forest. -/
theorem forward_mask : (Greedy.run (31,data)).1 = GMP.mask (stage 0) := by
  have blockers : ∀ p : Fin 21, p ∉ stage 0 →
      let left := decide (p.val%5 = 2)
      let q := if left then p-2 else p-3
      q ∈ stage 0 ∧ q.val < p.val ∧ G.edge (p,left) = G.edge (q,!left) := by decide
  have early : ∀ p ∉ stage 0, ∃ q ∈ stage 0, q.val < p.val ∧
      ∃ a b, G.edge (p,a) = G.edge (q,b) := by
    intro p hp
    obtain ⟨hq,lt,same⟩ := blockers p hp
    exact ⟨_,hq,lt,_,_,same⟩
  have eq : GMP.encode G = (31,data) := Endpoints.roundtrip _
  exact (congrArg (fun x => (Greedy.run x).1 = GMP.mask (stage 0)) eq).mp
    (forward_by (feasible 0) early)

/-- Decreasing labels give the optimum of thirteen. The size test
still requests continuation because its upper bound is fifteen. -/
theorem reverse_mask :
    (Screen.front.eval (31,data)).1 = (((31,data),GMP.mask (stage 4)),false) := by
  have blockers : ∀ p : Fin 21, p ∉ stage 4 →
      p+2 ∈ stage 4 ∧ p.val < (p+2).val ∧ G.edge (p,false) = G.edge (p+2,true) := by decide
  have early : ∀ p ∉ stage 4, ∃ q ∈ stage 4, p.val < q.val ∧
      ∃ a b, G.edge (p,a) = G.edge (q,b) := by
    intro p hp
    obtain ⟨hq,lt,same⟩ := blockers p hp
    exact ⟨_,hq,lt,false,true,same⟩
  have fail : Screen.full 31 21 (stage 4).card = false := by rw [sizes]; decide
  have result := backward_by (feasible 4) early
  rw [fail] at result
  have eq : GMP.encode G = (31,data) := Endpoints.roundtrip _
  exact (congrArg (fun x => (Screen.front.eval x).1 = ((x,GMP.mask (stage 4)),false)) eq).mp
    result

end Orders

#print axioms forward_mask
#print axioms reverse_mask

/-! ## The second test certifies the answer

The missing spokes of each block repeat edges of the selected
labels. Thus the decreasing scan spans despite the failed size test.
-/

section Ending

open GMP.Execution

theorem spans : SpanCheck.Spans G (stage 4) := by
  have route : ∀ (p : Fin 21) (b : Bool), p ∉ stage 4 →
      let q := if b then p+3 else p+2
      q ∈ stage 4 ∧ G.edge (q,!b) = G.edge (p,b) := by decide
  rintro ⟨p,b⟩
  by_cases hp : p ∈ stage 4
  · exact Submodule.subset_span ⟨(p,b),mem_positions.mpr hp,rfl⟩
  let q := if b then p+3 else p+2
  have seen : q ∈ stage 4 ∧ G.edge (q,!b) = G.edge (p,b) := route p b hp
  refine Submodule.subset_span ⟨(q,!b),mem_positions.mpr seen.1,?_⟩
  funext v
  simp only [incidence,endsAt,seen.2]

theorem second_mask :
    ((SpanCheck.front false).eval (31,data)).1 = (((31,data),GMP.mask (stage 4)),true) := by
  have eq : GMP.encode G = (31,data) := Endpoints.roundtrip _
  have bits : (Screen.front.eval (GMP.encode G)).1.1.2 = GMP.mask (stage 4) :=
    (congrArg (fun x => (Screen.front.eval x).1.1.2 = GMP.mask (stage 4)) eq).mpr
      (congrArg (fun t : Screen.Answer × Bool => t.1.2) reverse_mask)
  exact (congrArg (fun x => ((SpanCheck.front false).eval x).1 =
    ((x,GMP.mask (stage 4)),true)) eq).mp (SpanCheck.hit_descending bits spans)

private theorem after_miss (f g : Shortcut.Check) (rest : List Shortcut.Check)
    (x : GMP.Input) (mask : Array Bool)
    (miss : (f.eval x).1 = ((x,mask),false)) (hit : (g.eval x).1 = ((x,mask),true))
    (p : GraphicCode) :
    (Shortcut.compile (f :: g :: rest) p).Executes x
      (mask,((f.eval x).2 ++ [.assign,.guard]) ++ ((g.eval x).2 ++ [.assign,.guard])) := by
  refine Shortcut.hit (fs := f :: g :: rest) ?_ p
  simp only [Shortcut.probe,miss,hit,Bool.false_eq_true,ite_false,ite_true]

/-- The whole execution consists of two tests, independent of the
cutoff and of every instruction in the general continuation. -/
theorem two_tests (L : ℕ) (p : GraphicCode) :
    let x : GMP.Input := (31,data)
    (Shortcut.compile (Shortcut.tests L) p).Executes x
      (GMP.mask (stage 4),((Screen.front.eval x).2 ++ [.assign,.guard]) ++
        (((SpanCheck.front false).eval x).2 ++ [.assign,.guard])) :=
  after_miss Screen.front (SpanCheck.front false) [SpanCheck.front true,Enumerate.front L]
    (31,data) (GMP.mask (stage 4)) reverse_mask second_mask p

end Ending

#print axioms spans
#print axioms second_mask
#print axioms two_tests
#guard ((Screen.front.eval (31,data)).2.length + 2 == 3094)
#guard (((SpanCheck.front false).eval (31,data)).2.length + 2 == 4903)
#guard (Greedy.run (31,data)).2 == 2739

end GMP.FourStars
