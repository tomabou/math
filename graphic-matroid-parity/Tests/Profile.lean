import GMP.Screen.Exact

/-!
# Exact event histograms for the initial forest test

A regression on every valid input. Give each event an arbitrary natural
weight. The total through the last guard is affine in the input
dimensions, the number selected, and the sum of the walk depths. Taking
indicator weights gives the nine reported counters. These calculations
are external to the solver.
-/

namespace GMP.Screen.Histogram

open GMP.Execution GMP.Execution.ScalarTrace GMP.Reduction.ArrayCode

variable (w : Event → ℕ) {X Y Z E : Type}

/-- Sum over an actual chronological list. -/
def tally : List Event → ℕ
  | [] => 0
  | e :: es => w e + tally es

private theorem appended (a b : List Event) :
    tally w (a ++ b) = tally w a + tally w b := by
  induction a <;> simp_all [tally,Nat.add_assoc]

private def fee (p : P X Y) (x : X) := tally w (p.eval x).2
private def tfee (t : T X Y) (x : X) := tally w (t.eval x).2

private theorem bind (t : T X Y) (q : P (X × Y) Z) (x : X) :
    fee w (.bind t q) x = tfee w t x + (w .assign + fee w q (x,(val t x).1)) := by
  simp only [fee,tfee,Code.eval,join,appended,tally,val,erase_val]

private theorem pipe (p : P X Y) (q : P Y Z) (x : X) :
    fee w (.pipe p q) x = fee w p x + (w .assign + fee w q (run p x).1) := by
  simp only [fee,Code.eval,join,appended,tally,run,erase_val]

private theorem input (v : M X Y) (p : P Y Z) (x : X) :
    fee w (.input v p) x = fee w p (v.run x) := rfl

private theorem output (p : P X Y) (v : M Y Z) (x : X) :
    fee w (.output p v) x = fee w p x := rfl

private theorem frame (p : P X Y) (z : Z × X) : fee w (.frame p) z = fee w p z.2 := rfl
private theorem value (v : M X Y) (x : X) : fee w (.value v) x = 0 := rfl

private theorem branch (t : T X Bool) (p q : P X Y) (x : X) :
    fee w (.branch t p q) x =
      tfee w t x + (w .guard + if (val t x).1 then fee w p x else fee w q x) := by
  have pay (b : Log Bool) (u v : Log Y) :
      tally w (choose b (fun _ => u) (fun _ => v)).2 =
        tally w b.2 + (w .guard + if b.1 then tally w u.2 else tally w v.2) := by
    rcases b with ⟨b,events⟩
    cases b <;> simp [choose,appended,tally]
  exact pay (t.eval x) (p.eval x) (q.eval x)

private theorem into (v : V X Y) (t : T Y Z) (x : X) :
    tfee w (.input v t) x = tfee w t (v.run x) := rfl

private theorem loop (n : V X ℕ) (p : P (ℕ × X) X) (x : X) :
    fee w (.loop n p) x = tally w (repeatFrom p.eval (n.run x) 0 x).2 := rfl

private theorem loop_more (p : P (ℕ × X) X) (n i : ℕ) (x : X) :
    tally w (repeatFrom p.eval (n+1) i x).2 =
      tally w (repeatFrom p.eval n i x).2 + w .guard + w .arithmetic +
        fee w p (i+n,(Cost.loopFrom (fun j z => run p (j,z)) n i x).1) := by
  induction n generalizing i x with
  | zero =>
    simp only [repeatFrom,tally,appended,Cost.loopFrom,fee,Nat.add_zero]
    omega
  | succ n ih =>
    have one (k j : ℕ) (z : X) :
        tally w (repeatFrom p.eval (k+1) j z).2 =
          w .guard + (fee w p (j,z) +
            (w .arithmetic + tally w (repeatFrom p.eval k (j+1) (run p (j,z)).1).2)) := by
      rw [repeatFrom]
      simp only [tally,appended,fee,run,erase_val]
    rw [one,ih,one,Cost.loopFrom,show i+1+n = i+(n+1) by omega]
    dsimp only
    omega

private theorem loop_next (p : P (ℕ × X) X) (n : ℕ) (x : X) :
    tally w (repeatFrom p.eval (n+1) 0 x).2 =
      tally w (repeatFrom p.eval n 0 x).2 + w .guard + w .arithmetic +
        fee w p (n,(Cost.loop n (fun j z => run p (j,z)) x).1) := by
  simpa only [Nat.zero_add,Cost.loop] using loop_more w p n 0 x

section

/-! A strict link adds one complete visit and one increment. The
zero-fuel case is kept here so the trace calculation is total. -/

private def visit := w .load + w .compare + 2*w .assign + 2*w .guard
private def hop := visit w + w .arithmetic

private def walk (a : Array ℕ) (f v : ℕ) :=
  (if depth a f v = f then w .guard else visit w) + depth a f v * hop w

private theorem stopped (a : V X (Array ℕ)) (x : X) (f i v : ℕ) :
    tally w (stopFrom (seek a).eval f i (x,v)).2 = walk w (a.run x) f v := by
  induction f generalizing i v with
  | zero => simp [stopFrom,tally,walk,depth]
  | succ f ih =>
    have act : (seek a).eval (i,x,v) =
        (((x,load (a.run x) v),decide (load (a.run x) v = v)),
          [.load,.assign,.compare,.assign]) := rfl
    rw [stopFrom,act,walk,depth]
    by_cases h : load (a.run x) v = v
    · simp only [h,decide_true,ite_true,Nat.zero_ne_add_one,ite_false,zero_mul,tally,
        appended,visit]
      omega
    have step (k : ℕ) : k + 1 = f + 1 ↔ k = f := by omega
    simp only [h,decide_false,Bool.false_eq_true,ite_false,tally,appended,ih,walk,
      step,Nat.add_mul,one_mul,hop,visit]
    omega

private def rootFee (a : Array ℕ) (v : ℕ) := w .load + (w .assign + walk w a a.size v)

private theorem root_fee (a : V X (Array ℕ)) (v : V X ℕ) (x : X) :
    fee w (root a v) x = rootFee w (a.run x) (v.run x) := by
  let c : V (X × ℕ) (Array ℕ) := .comp (.fst .arg) a
  let n := (a.run x).size
  change w .load + (w .assign + tally w (stopFrom (seek c).eval n 0 ((x,n),v.run x)).2) = _
  rw [stopped]
  rfl

private def sides (a : Array ℕ) (e : Edge) :=
  rootFee w a e.1 + (w .assign + (rootFee w a e.2 + w .assign))

private def four (a : Array ℕ) (e : Pair) :=
  sides w a e.1 + (w .assign + (sides w a e.2 + w .assign))

private theorem side_fee (a : V X (Array ℕ)) (e : V X Edge) (x : X) :
    fee w (endpoints a e) x = sides w (a.run x) (e.run x) := by
  simp only [endpoints,pipe,root_fee,root_run,keep,ReadView.run,value,Nat.add_zero,sides]

private theorem four_fee (a : V X (Array ℕ)) (e : V X Pair) (x : X) :
    fee w (locate a e) x = four w (a.run x) (e.run x) := by
  simp only [locate,pipe,side_fee,endpoints_run,keep,ReadView.run,value,Nat.add_zero,four]

variable {n m : ℕ} {c : Greedy.Color n} {d : Cells}

private theorem root_ok (h : Greedy.Valid c d) (v : Fin n) :
    rootFee w d.1 v.val =
      w .load + w .assign + visit w + depth d.1 n v.val * hop w := by
  have hn := v.pos.ne'
  have room : Nat.log 2 n + 1 ≤ n := Nat.log_lt_self 2 hn
  have short : n < 2^(Nat.log 2 n + 1) * Greedy.weight d v :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans_le
      (Nat.le_mul_of_pos_right _ (h.positive v))
  have cap := (h.climb _ n 0 v room short).2.trans (Nat.mul_le_mul_left 7 room)
  have time := root_cost h v
  simp only [Greedy.root,Cost.bind,Cost.size,h.space,Cost.repeatUntil] at time
  have ne : depth d.1 n v.val ≠ n := by omega
  rw [rootFee,walk,h.space,ite_eq_right ne]
  omega

private theorem four_ok (h : Greedy.Valid c d) (e f : Greedy.Endpoints n) :
    four w d.1 (pairIndex (e,f)) =
      4*w .compare + 8*w .load + 18*w .assign + 8*w .guard +
        pairDepth d.1 n (pairIndex (e,f)) * hop w := by
  simp only [four,sides,pairDepth,pairIndex,edgeIndex,root_ok w h e.1,root_ok w h e.2,
    root_ok w h f.1,root_ok w h f.2,Nat.add_mul,visit]
  omega

end

section

/-! Once the roots are known, either outcome of the comparison
of their sizes takes the same six events. Rejection skips two parent
writes, two size writes and the mask store. -/

private theorem bind_events (t : T X Y) (u : T (X × Y) Z) (x : X) :
    ((ScalarTerm.bind t u).eval x).2 =
      (t.eval x).2 ++ .assign :: (u.eval (x,(t.eval x).1)).2 := rfl

private theorem choice_events (t : T X Bool) (d e : Format K false Y) (u v : V X Y) (x : X) :
    ((ScalarTerm.branch t (.value d u) (.value e v)).eval x).2 =
      (t.eval x).2 ++ [.guard] := by
  have free (b : Log Bool) (l r : Y) :
      (choose b (fun _ => pureVal l) (fun _ => pureVal r)).2 = b.2 ++ [.guard] := by
    rcases b with ⟨b,es⟩
    cases b <;> rfl
  exact free (t.eval x) (u.run x) (v.run x)

private theorem smaller_events (x : Array ℕ × Edge) :
    (smaller.eval x).2 = [.load,.assign,.load,.assign,.compare,.guard] := by
  simp only [smaller,bind_events,choice_events]
  rfl

private theorem project_events (x : Edge × ℕ) : (project.eval x).2 = [.compare,.guard] := by
  simp only [project,choice_events]
  rfl

private theorem labels_fee (x : Array ℕ × ℕ) :
    tfee w labels x = 4*w .arithmetic + 4*w .load + 10*w .assign := by
  change tally w [.arithmetic,.assign,.load,.assign,.arithmetic,.assign,.load,.assign,.assign,
    .arithmetic,.assign,.load,.assign,.arithmetic,.assign,.load,.assign,.assign] = _
  simp only [tally]
  omega

private theorem trial_fee (x : Array ℕ × Pair) :
    tfee w trial x = 2*w .load + 3*w .compare + 3*w .guard + 5*w .assign := by
  have tape : (trial.eval x).2 =
      [.load,.assign,.load,.assign,.compare,.guard,.assign,.compare,.guard,.assign,
        .compare,.guard,.assign] := by
    simp only [trial,ScalarTerm.eval,join,smaller_events,project_events]
    rfl
  simp only [tfee,tape,tally]
  omega

private theorem safe_fee (x : Pair) :
    tfee w safe x = 2*w .compare + 3*w .logic + 4*w .assign := by
  change tally w [.compare,.assign,.logic,.assign,.compare,.assign,.logic,.assign,.logic] = _
  simp only [tally]
  omega

private theorem attach_fee (x : Edge × Cells) :
    fee w attach x = 2*w .load + w .arithmetic + 2*w .store + 5*w .assign := by
  change tally w [.load,.assign,.load,.assign,.arithmetic,.assign,.store,.assign,
    .store,.assign] = _
  simp only [tally]
  omega

private def bonus := 2*w .arithmetic + w .compare + 6*w .load + 5*w .store + 16*w .assign + w .guard

private theorem accept_fee (z : E × ℕ × Greedy.Working × Pair) : fee w accept z = bonus w := by
  have update {X Y : Type} (a : M X (Y × Array Bool)) (i : V X ℕ) (v : V X Bool) (x : X) :
      fee w (.update .bit a i v) x = w .store := rfl
  simp only [accept,input,pipe,frame,commit,second,bind,into,attach_fee,update,
    value,bonus]
  simp only [tfee,smaller_events,tally]
  omega

private theorem attempt_fee (z : E × ℕ × Greedy.Working × Pair) :
    fee w attempt z = 2*w .compare + 3*w .logic + 4*w .assign + w .guard +
      if (Greedy.passes z.2.2.2).1 then bonus w else 0 := by
  simp only [attempt,branch,into,val_input,ReadView.run,safe_run,safe_fee,value,accept_fee]
  omega

private def proposal (a : Array ℕ) (i : ℕ) (s : Greedy.Working) :=
  let p := (readPair a i).1
  let r := (Greedy.locate s.1.1 p).1
  let t := (Greedy.plan s.1.2 r).1
  (4*w .arithmetic + 4*w .load + 10*w .assign) +
    (w .assign + (four w s.1.1 p +
      (w .assign + ((2*w .load + 3*w .compare + 3*w .guard + 5*w .assign) +
        (w .assign + (2*w .compare + 3*w .logic + 4*w .assign + w .guard +
          if (Greedy.passes t).1 then bonus w else 0))))))

private theorem offer_fee (edges : V E (Array ℕ)) (z : ℕ × E × Greedy.Working) :
    fee w (offer edges) z = proposal w (edges.run z.2.1) z.1 z.2.2 := by
  simp only [offer,bind,into,labels_fee,pipe,four_fee,input,attempt_fee,trial_fee,
    val_input,labels_run,ReadView.run,locate_run,keep,trial_run]
  rfl

private theorem step_fee (i : ℕ) (z : State) :
    fee w step (i,z) = 2*w .arithmetic + 2*w .assign +
      proposal w z.1.1.2 (z.1.2-(i+1)) z.2 := by
  have one : val (.idx .add (.fst .arg) (number 1)) (i,z) = (i+1,1) := rfl
  have two : val (.idx .sub (.snd (.fst (.snd (.fst .arg)))) (.snd .arg))
      ((i,z),i+1) = (z.1.2-(i+1),1) := rfl
  have plus {X : Type} (a b : V X ℕ) (x : X) : tfee w (.idx .add a b) x = w .arithmetic := rfl
  have sub {X : Type} (a b : V X ℕ) (x : X) : tfee w (.idx .sub a b) x = w .arithmetic := rfl
  simp only [step,bind,plus,sub,one,two,input,offer_fee,Transfer.run,ReadView.run]
  omega

end

section

/-! A single reverse-order trial contributes its base price,
one allowance per strict link, and the acceptance surcharge. -/

private def base := 7*w .arithmetic + 9*w .compare + 3*w .logic + 14*w .load +
  42*w .assign + 13*w .guard

variable {n m : ℕ} {G : Instance (Fin n) (Fin m)}

private theorem offered {J : Finset (Fin m)} {p : Fin m} {s : Greedy.Working}
    (h : Greedy.Snapshot G J s) (fresh : p ∉ J) :
    3*w .arithmetic + 2*w .assign + w .guard +
      proposal w (GMP.encode G).2 p.val s + J.card * bonus w =
    base w + pairDepth s.1.1 n (raw G p) * hop w + (Greedy.next G J p).card * bonus w := by
  obtain ⟨_,c,st⟩ := h
  have test : Driver.Serial.test G.matrix (insert p J) = true ↔
      (Greedy.passes (Greedy.trial G s.1 c p)).1 = true :=
    (Driver.Serial.test_iff _ _).trans
      ((G.feasible_iff_independent _).symm.trans (st.accepts fresh).symm)
  have charge :
      (if (Greedy.passes (Greedy.trial G s.1 c p)).1 then bonus w else 0) +
       J.card * bonus w = (Greedy.next G J p).card * bonus w := by
    unfold Greedy.next
    by_cases pass : (Greedy.passes (Greedy.trial G s.1 c p)).1 = true
    · rw [ite_eq_left pass,ite_eq_left (test.mpr pass),Finset.card_insert_of_notMem fresh]
      rw [Nat.add_mul,one_mul,Nat.add_comm]
    rw [ite_eq_right pass,ite_eq_right (mt test.mp pass),Nat.zero_add]
  have first := (st.valid.locate_spec (G.edge (p,false)) (G.edge (p,true))).1
  have all := four_ok w st.valid (G.edge (p,false)) (G.edge (p,true))
  simp only [proposal,readPair_eq,raw,first,Greedy.plan_eq,all,base]
  unfold Greedy.trial at charge
  omega

private def seed (x : GMP.Input) (m : ℕ) : State :=
  ((x,m),(Greedy.start x.1).1,Array.replicate m false)

private def trials (x : GMP.Input) (m i : ℕ) := tally w (repeatFrom step.eval i 0 (seed x m)).2

private theorem next_trials (x : GMP.Input) (m i : ℕ) :
    trials w x m (i+1) =
      trials w x m i + w .guard + w .arithmetic + fee w step (i,(prefixRun x m i).1) :=
  loop_next w step i (seed x m)

private theorem next_state (x : GMP.Input) (m i : ℕ) :
    let s := (prefixRun x m i).1
    (prefixRun x m (i+1)).1.2 =
      (Greedy.offer s.1.1.2 (s.1.2-(i+1)) s.2).1 := by
  simp only [prefixRun,Cost.loop_succ,step_run]

private theorem trials_fee (G : Instance (Fin n) (Fin m)) (i : ℕ) (hi : i ≤ m) :
    let x := GMP.encode G
    let q := (decode m (prefixRun x m i).1.2.2).card
    trials w x m i = w .guard + i * base w + q * bonus w + totalDepth x m i * hop w := by
  induction i with
  | zero =>
    have b : (prefixRun (GMP.encode G) m 0).1.2.2 = GMP.mask (∅ : Finset (Fin m)) :=
      (Greedy.initial G).1
    simp only [b,decode_mask,Finset.card_empty,totalDepth,Finset.range_zero,
      Finset.sum_empty,zero_mul,Nat.add_zero]
    rfl
  | succ i ih =>
    obtain ⟨env,J,prior,small,_⟩ := running G i (by omega)
    let p : Fin m := ⟨m-(i+1),by omega⟩
    have fresh : p ∉ J := by
      intro h
      have := small p h
      dsimp [p] at this
      omega
    have paid := offered w prior fresh
    have read : readPair (GMP.encode G).2 (m-(i+1)) = (raw G p,18) := readPair_eq G p
    have plus :
        totalDepth (GMP.encode G) m (i+1) = totalDepth (GMP.encode G) m i +
          pairDepth (prefixRun (GMP.encode G) m i).1.2.1.1 n (raw G p) := by
      rw [totalDepth,Finset.sum_range_succ,read]
      rfl
    have accepted := (prior.offer fresh).1.1
    dsimp only [p] at paid accepted plus
    simp only [next_trials,ih (by omega),step_fee,next_state,env,prior.1,accepted,decode_mask,
      plus,Nat.add_mul,one_mul]
    omega

end

section

/-! Initialization and the scan with the actual initial arrays. -/

private def cell := w .guard + w .store + w .arithmetic
private def vertex := cell w + (cell w + w .assign) + cell w

private theorem initialized (d : Format K false Y) (hw : d.width = 1) (n : V X ℕ)
    (v : V X Y) (x : X) :
    fee w (.extend d n v) x = w .guard + n.run x * cell w := by
  have fill (i : ℕ) : tally w (fillCells d (v.run x) i).2 = w .guard + i * cell w := by
    induction i with
    | zero => simp [fillCells,tally]
    | succ i ih =>
      simp only [fillCells,Format.access_eq,hw,List.replicate_one,tally,appended,ih,
        Nat.add_mul,one_mul,cell]
      omega
  exact fill (n.run x)

private theorem tabulated (x : X × Array ℕ) (i : ℕ) :
    tally w (repeatFrom (@initStep X).eval i 0 x).2 = w .guard + i * (cell w + w .assign) := by
  have body (z : ℕ × X × Array ℕ) : fee w initStep z = w .assign + w .store := rfl
  induction i with
  | zero => simp [repeatFrom,tally]
  | succ i ih =>
    rw [loop_next,ih,body,Nat.add_mul,one_mul]
    unfold cell
    omega

private theorem parents_fee (n : V X ℕ) (x : X) :
    fee w (parents n) x = w .guard + n.run x * cell w +
      (w .assign + (w .guard + n.run x * (cell w + w .assign))) := by
  have init := run_extend (.index (F := K)) rfl n (number 0) x
  simp only [parents,pipe,initialized w .index rfl,loop,tabulated,init,ReadView.run,keep]

private theorem forest_fee (n : V X ℕ) (x : X) :
    fee w (forest n) x = 3*w .guard + 3*w .assign + n.run x * vertex w := by
  simp only [forest,pipe,parents_fee,parents_run,initialized w .index rfl,keep,ReadView.run,
    value,vertex,Nat.mul_add]
  omega

private theorem start_fee (n m : V X ℕ) (x : X) :
    fee w (start n m) x = 4*w .guard + 4*w .assign + n.run x * vertex w + m.run x * cell w := by
  simp only [start,pipe,forest_fee,forest_run,output,initialized w .bit rfl,keep,ReadView.run]
  omega

variable {n m : ℕ}

private theorem scan_fee (G : Instance (Fin n) (Fin m)) :
    let x := GMP.encode G
    fee w scan x = w .arithmetic + w .load + 7*w .assign + 4*w .guard +
      n * vertex w + m * cell w + trials w x m m := by
  have read (x : GMP.Input) : tfee w pairs x = w .load + (w .assign + w .arithmetic) := rfl
  have hn : (GMP.encode G).1 = n := rfl
  simp only [scan,bind,read,output,pairs_run,numPairs_encode,sweep,pipe,start_fee,loop,
    start_run,keep,ReadView.run,Cost.bind,Cost.alloc,hn,trials,seed]
  omega

end

section

/-! Counting the mask reads one bit per label and increments once
for each selected pair. -/

private def recount := w .arithmetic + w .load + w .assign + 2*w .guard
private def increment := w .arithmetic + w .assign

private theorem counted_one (z : Counter) (i : ℕ) :
    fee w countStep (i,z) = w .load + w .assign + w .guard +
      if z.1.1.2[i]?.getD false then increment w else 0 := by
  have read : val (.read .bit (.snd (.fst (.fst (.snd .arg)))) (.fst .arg)
      (flag false)) (i,z) = (z.1.1.2[i]?.getD false,1) := rfl
  have weight : tfee w (.read .bit (.snd (.fst (.fst (.snd .arg)))) (.fst .arg)
      (flag false)) (i,z) = w .load := rfl
  have bit (b : Bool) : val (.value .bit (.snd .arg)) ((i,z),b) = (b,0) := rfl
  have free (b : Bool) : tfee w (.value .bit (.snd .arg)) ((i,z),b) = 0 := rfl
  have add {X : Type} (a b : V X ℕ) (x : X) : tfee w (.idx .add a b) x = w .arithmetic := rfl
  simp only [countStep,bind,branch,read,weight,bit,free,add,value,increment]
  split <;> omega

variable {m : ℕ}

private theorem counted_all (x : GMP.Input) (J : Finset (Fin m)) :
    let z := ((x,GMP.mask J),m)
    fee w count (z,0) = w .guard + m * recount w + J.card * increment w := by
  let z := ((x,GMP.mask J),m)
  have bill (i : ℕ) (hi : i ≤ m) :
      (Cost.loop i (fun j y => run countStep (j,y)) (z,0)).1 = (z,(before J i).card) ∧
      tally w (repeatFrom countStep.eval i 0 (z,0)).2 =
        w .guard + i * recount w + (before J i).card * increment w := by
    induction i with
    | zero =>
      have e : before J 0 = ∅ := by simp [before]
      rw [e,Finset.card_empty,zero_mul,zero_mul]
      exact ⟨rfl,rfl⟩
    | succ i ih =>
      obtain ⟨state,events⟩ := ih (by omega)
      rw [loop_next,Cost.loop_succ]
      simp only [state,events,counted_one]
      simp only [z,count_step,bump J i hi]
      split <;> exact ⟨rfl,by simp only [recount,Nat.add_mul,one_mul]; omega⟩
  have e : before J m = J := Finset.filter_true_of_mem fun j _ => j.isLt
  have h := (bill m le_rfl).2
  rw [e] at h
  exact h

private theorem check_fee (x : GMP.Input) (J : Finset (Fin m)) :
    fee w check (x,GMP.mask J) = 2*w .arithmetic + 2*w .compare + w .logic +
      w .load + 7*w .assign + w .guard + m * recount w + J.card * increment w := by
  have sz : val (.size (.snd .arg)) (x,GMP.mask J) = (m,1) := by
    change ((GMP.mask J).size,1) = _
    rw [GMP.size_mask]
  have szfee : tfee w (.size (.snd .arg)) (x,GMP.mask J) = w .load := rfl
  have charge (z : Counter) :
      tfee w test z = 2*w .arithmetic + 2*w .compare + w .logic + 4*w .assign := by
    change tally w [.compare,.assign,.arithmetic,.assign,.arithmetic,.assign,
      .compare,.assign,.logic] = _
    simp only [tally]
    omega
  simp only [check,bind,input,pipe,sz,szfee,Transfer.run,ReadView.run,number,
    counted_all,charge,value]
  omega

end

section

/-! The last two events are the assignment and guard that decide
whether to enter the continuation. Both outcomes include them. -/

/-- Predicted number of occurrences of a single event. -/
def expected (n m q D : ℕ) : Event → ℕ
  | .arithmetic => 3 + 3*n + 9*m + 3*q + D
  | .compare => 2 + 9*m + q + D
  | .field | .zeroTest => 0
  | .logic => 1 + 3*m
  | .load => 2 + 15*m + 6*q + D
  | .store => 3*n + m + 5*q
  | .assign => 16 + n + 43*m + 17*q + 2*D
  | .guard => 7 + 3*n + 16*m + q + 2*D

def predicted (n m q D : ℕ) :=
  let t := expected n m q D
  w .arithmetic * t .arithmetic + w .compare * t .compare +
  w .logic * t .logic + w .load * t .load + w .store * t .store +
  w .assign * t .assign + w .guard * t .guard

private theorem combine (n m q D : ℕ) :
    w .arithmetic + w .load + 7*w .assign + 4*w .guard +
        n * vertex w + m * cell w +
        (w .guard + m * base w + q * bonus w + D * hop w) +
      (w .assign + (2*w .arithmetic + 2*w .compare + w .logic +
        w .load + 7*w .assign + w .guard + m * recount w + q * increment w)) +
      (w .assign + w .guard) = predicted w n m q D := by
  simp only [predicted,expected,vertex,cell,base,bonus,hop,visit,recount,increment]
  ring

variable {n m : ℕ}

private theorem dispatch (p : P X (Answer × Bool)) (x : X) (J : Finset (Fin m)) (n D : ℕ)
    (mask : (run p x).1.1.2 = GMP.mask J)
    (time : fee w p x + (w .assign + w .guard) = predicted w n m J.card D) :
    let z := p.eval x
    tally w (z.2 ++ [Event.assign,Event.guard]) = predicted w n m (decode m z.1.1.2).card D := by
  have v : (p.eval x).1.1.2 = GMP.mask J := mask
  simp only [v,decode_mask,appended]
  exact time

/-- Allow an arbitrary natural price for each event class. -/
theorem weighted (G : Instance (Fin n) (Fin m)) :
    let x := GMP.encode G
    let z := front.eval x
    tally w (z.2 ++ [Event.assign,Event.guard]) =
      predicted w n m (decode m z.1.1.2).card (totalDepth x m m) := by
  obtain ⟨same,J,⟨bits,_⟩,_,_⟩ := running G m le_rfl
  have display : (run scan (GMP.encode G)).1 = (GMP.encode G,GMP.mask J) := by
    have hn : (GMP.encode G).1 = n := rfl
    simp only [scan,run_bind,pairs_run,numPairs_encode,run_output,Transfer.run,sweep,run_pipe,
      start_run,Cost.bind,keep,ReadView.run,Cost.alloc,hn,run_loop]
    simp only [prefixRun,hn] at same bits
    rw [same,bits]
  have body := trials_fee w G m le_rfl
  simp only [bits,decode_mask] at body
  obtain ⟨cert,_⟩ := check_run (GMP.encode G) J
  refine dispatch w front (GMP.encode G) J n (totalDepth (GMP.encode G) m m) ?_ ?_
  · simp only [front,run_pipe,Cost.bind,display,cert]
  simp only [front,pipe,scan_fee,display,check_fee,body]
  exact combine w n m J.card _

private def indicator (e a : Event) := if a = e then 1 else 0

private theorem occurrences (e : Event) (es : List Event) :
    tally (indicator e) es = es.count e := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    by_cases h : a = e
    · subst a
      simp [tally,indicator,ih,Nat.add_comm]
    simp [tally,indicator,ih,h]

private theorem select (e : Event) (n m q D : ℕ) :
    predicted (indicator e) n m q D = expected n m q D e := by
  cases e <;> simp [predicted,expected,indicator]

private theorem readout (p : P X (Answer × Bool)) (x : X) (e : Event) (n m D : ℕ)
    (h : let z := p.eval x
         tally (indicator e) (z.2 ++ [Event.assign,Event.guard]) =
           predicted (indicator e) n m (decode m z.1.1.2).card D) :
    let z := p.eval x
    (z.2 ++ [Event.assign,Event.guard]).count e = expected n m (decode m z.1.1.2).card D e := by
  simp only [occurrences,select] at h
  exact h

/-- Every counter printed for the prefix has the stated value, for
every valid raw endpoint array, including a miss of the stopping test. -/
theorem profile {a : Array ℕ} (h : Endpoints.Valid n m a) (e : Event) :
    let z := front.eval (n,a)
    (z.2 ++ [Event.assign,Event.guard]).count e =
      expected n m (decode m z.1.1.2).card (totalDepth (n,a) m m) e := by
  let claim (x : GMP.Input) : Prop :=
    let z := front.eval x
    (z.2 ++ [Event.assign,Event.guard]).count e =
      expected n m (decode m z.1.1.2).card (totalDepth x m m) e
  have on_graph (G : Instance (Fin n) (Fin m)) : claim (GMP.encode G) :=
    readout front (GMP.encode G) e n m (totalDepth (GMP.encode G) m m)
      (weighted (indicator e) G)
  exact Eq.mp (congrArg claim (Endpoints.roundtrip h)) (on_graph (Endpoints.graph h))

end

end GMP.Screen.Histogram
