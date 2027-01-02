import NR53.LadRound

/-! Composition of the query and the upward pass. Closed centers
and centers beyond the block quota have a constant-time branch. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ladder
open UMP.Root UMP.Root.UnitStep UMP.Root.UnitStep.Stack
variable {F R J T S : Type} [Field F] [DecidableEq F]
  {X : Type} {I : Type*} {U : I → ℝ}
variable {k i b t n w : ℕ} {s : ℝ}

section

theorem fixed_increment {b : X → ℕ} {c : X → Counts} (v : Fixed F b) (a : Fixed F c) :
    Fixed F (fun i => increment (b i) (c i)) := by
  have n := a.snd.fst.inc (.num 1)
  have e := n.eq v
  exact (a.fst.inc (.num 1)).pair ((e.by_test (.num 0) n).pair
    (e.by_test (a.snd.snd.inc (.num 1)) a.snd.snd))

theorem fixed_awake : Fixed F (@awake F) := by
  have v := Fixed.var (X := TrialInput F) (F := F)
  have a := (v.snd.snd.fst.fst.get v.fst.fst.fst).fst.snd
  exact (a.get v.fst.snd.fst).both (a.get v.fst.snd.snd)

theorem fixed_saved {x : X → TrialInput F} {r : X → Reply} (a : Fixed F x)
    (v : Fixed F r) : Fixed F (fun i => saved (x i) (r i)) :=
  v.snd.snd.put a.fst.fst.fst a.fst.snd

theorem fixed_reset : Fixed F (fun t : TrialInput F × Reply => reset t.1 t.2) := by
  have v := Fixed.var (F := F) (X := TrialInput F × Reply)
  have b := v.fst.fst.fst.snd
  have q := (v.fst.snd.fst.snd.fst.inc (.num 1)).eq b
  exact ((b.pair ((Fixed.bit true).pair q)).pair
    (fixed_saved v.fst v.snd)).pair v.fst.snd.snd.fst

variable {x : I → TrialInput F}

theorem paid_check (h : Budget U) (v : ∀ i, ((check (x i)).2:ℝ) ≤ U i) :
    Paid F x (fun i => (check (x i)).1) U := by
  have a := Paid.input (a := x) (T := U) (F := F)
  have q := (a.fst.snd.thenFixed ((Fixed.bit true).pair Fixed.var) h).pair
    (a.snd.snd.fst.fst.pair a.snd.snd.snd.fst)
  apply Paid.split h (p := fun i => awake (x i)) (fixed_awake.paid x h)
  · let J := {i // awake (x i) = true}
    let y := fun i : J => (((true,(x i).1.2),(x i).2.2.1.1,(x i).2.2.2.1),(x i).1.1.1)
    have d (i : J) : check (x i) = (routine F).visit (y i).2 (y i).1 := by
      simp only [check,i.property,↓reduceIte];rfl
    apply (((q.pair a.fst.fst.fst).pull (fun i : J => i.val)).seq
      ((query_paid.pull y).mono (fun i => by rw [← d];exact v i))).congr
    intro i;rw [d]
  · exact (((Fixed.bit false).paid x h).pair a.snd.snd.snd.fst |>.pull
      (fun i : {i // awake (x i) ≠ true} => i.val)).congr (fun i => by simp [check,i.property])

theorem paid_open (P : ProductSpec F s Thin) (hs : 2 ≤ s) (x : I → TrialInput F)
    (ok : ∀ i, (check (x i)).1.1 = true → Valid (reset (x i) (check (x i)).1) (x i).1.1.1) :
    Paid F x (fun i => finishStep (x i) (check (x i)).1) (fun i => openPrice s (x i)) := by
  let u := fun i => openPrice s (x i)
  have h : Budget u := fun i => (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
    (open_le (ok i))
  have a := Paid.input (F := F) (a := x) (T := u)
  have r := paid_check h (fun i => (le_add_of_nonneg_left zero_le_one).trans (open_le (ok i)))
  have z := a.pair r
  have g := Fixed.var (F := F) (X := TrialInput F × Reply)
  apply Paid.split h (p := fun i => (check (x i)).1.1) r.fst
  · let J := {i // (check (x i)).1.1 = true}
    let l := fun i : J => i.val
    have v := (z.thenFixed fixed_reset h).pair a.fst.fst.fst
    have w := paid_pass P hs (fun i : J => reset (x i) (check (x i)).1)
      (fun i => (x i).1.1.1) (fun i => ok i i.property)
    have d := (v.pull l).seq (w.mono (fun i => show _ ≤ u i by
      simp only [u,openPrice,i.property,↓reduceIte]
      exact le_add_of_nonneg_left (by positivity)))
    have inc := z.thenFixed (fixed_increment g.fst.fst.fst.snd g.fst.snd.fst) h
    have recd := z.thenFixed (g.fst.snd.snd.snd.snd.put g.fst.snd.fst.fst
      (fixed_saved g.fst g.snd)) h
    exact ((inc.pull l).pair (d.pair ((r.snd.pair recd).pull l))).congr
      (fun i => by simp [finishStep,i.property,l])
  · have d := a.snd.fst.pair (a.snd.snd.fst.pair (r.snd.pair a.snd.snd.snd.snd))
    exact (d.pull (fun i : {i // (check (x i)).1.1 ≠ true} => i.val)).congr
      (fun i => by simp [finishStep,i.property])

end

/-! A scalar identity adds the price of exactly one committed path.
A panel product is charged precisely when the counter wraps. -/
section
open Finset

section

def spent (s : ℝ) (b k : ℕ) (v : State F) :=
  (v.1.1:ℝ)*(1 + span b v.2.1 k*(2*b+1:ℝ)) + cursor v.2.1 k*(2*b+1:ℝ) +
    v.1.2.2 * products s b v.2.1 k

theorem span_eq (x : Job F) (b k : ℕ) :
    span b (pass x k) k = span b x.2 k := by
  unfold span
  simp only [same_size]

theorem products_eq (x : Job F) (b k : ℕ) :
    products s b (pass x k) k = products s b x.2 k := by
  unfold products
  simp only [same_size]

theorem spent_next (s : ℝ) (b k : ℕ) (x : State F) (ps : Picks)
    (r : Book) (a : Archive) :
    let q := Scheme.orderJob b x.1.2.1 ps x.2.1
    spent s b k (increment b x.1,pass q k,r,a) =
      spent s b k x + work s q k := by
  intro q
  dsimp only [spent]
  rw [span_eq,products_eq,work_eq]
  simp only [q,Scheme.orderJob,increment,decide_eq_true_eq]
  split <;> push_cast <;> ring

theorem balance (s : ℝ) (x : TrialInput F) (h : running x) :
    stepFee s x + spent s x.1.1.2 x.1.1.1 x.2 =
      1 + ((check x).2:ℝ) + spent s x.1.1.2 x.1.1.1 (step x) := by
  unfold running at h
  simp only [step,stepFee,h,↓reduceIte,finishStep,openPrice]
  split
  · rw [show reset x (check x).1 =
      Scheme.orderJob x.1.1.2 x.2.1.2.1 (saved x (check x).1) x.2.2.1 from rfl,spent_next]
    ring
  · simp [spent]

theorem paid_step (P : ProductSpec F s Thin) (hs : 2 ≤ s) (x : I → TrialInput F)
    (h : ∀ i, Prepared (x i)) :
    Paid F x (fun i => step (x i)) (fun i => stepFee s (x i)) := by
  let p := fun i => (x i).2.1.1 < (x i).1.1.2*(x i).1.1.2
  have g : Budget (fun i => stepFee s (x i)) := fun i => (h i).bound
  have a := Fixed.var (X := TrialInput F) (F := F)
  have b := a.fst.fst.snd
  apply Paid.test (p := p) g ((a.snd.fst.fst.lt (b.times b)).paid x g)
  · let l := fun i : {i // p i} => i.val
    apply ((paid_open P hs (fun i => x (l i)) (fun i => h (l i) i.property)).mono
      (fun i => le_of_eq (by rw [stepFee,ite_eq_left i.property]))).congr
    intro i;rw [step,ite_eq_left i.property]
  · exact Paid.input.snd.congr fun i => by rw [step,ite_eq_right i.property]

end

/-! The outer loop is bounded by the number of listed central pairs.
After the block fills even its skipped entries are charged. -/
section

abbrev ListData := ℕ × Picks
abbrev Sweep (F : Type) := Size × ListData × State F
abbrev argAt (u : Sweep F) (j : ℕ) (v : State F) : TrialInput F :=
  ((u.1,u.2.1.2 j),v)

def calcAt (u : Sweep F) := scan u.2.2 (fun j v => step (argAt u j v))
abbrev attempt (u : Sweep F) (j : ℕ) := argAt u j (calcAt u j)

def stops (u : Sweep F) := calcAt u u.2.1.1

def chargeAt (s : ℝ) (u : Sweep F) (j : ℕ) :=
  ∑ h ∈ range j, stepFee s (attempt u h)

def Safe (u : Sweep F) (j : ℕ) := ∀ i < j, Prepared (attempt u i)

def traceCost (s : ℝ) (u : Sweep F) := 1 + chargeAt s u u.2.1.1

variable {q : Sweep F} {j : ℕ}

theorem more (u : Sweep F) (j : ℕ) :
    calcAt u (j+1) = step (attempt u j) := rfl

theorem charge_more (s : ℝ) (u : Sweep F) (j : ℕ) :
    chargeAt s u (j+1) = chargeAt s u j + stepFee s (attempt u j) := by
  exact sum_range_succ _ _

theorem Safe.next (h : Safe q j) (a : Prepared (attempt q j)) : Safe q (j+1) := by
  intro i hi
  obtain t|rfl := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)
  · exact h _ t
  · exact a

theorem Safe.budget (h : Safe q j) : 0 ≤ chargeAt s q j :=
  sum_nonneg fun _ hi => zero_le_one.trans (h _ (mem_range.mp hi)).bound

theorem paid_loop (P : ProductSpec F s Thin) (hs : 2 ≤ s)
    (u : I → Sweep F) (v : ∀ i, Safe (u i) (u i).2.1.1) :
    Paid F u (fun i => stops (u i)) (fun i => traceCost s (u i)) := by
  let n := fun i => (u i).2.1.1
  let g := fun i j => stepFee s (attempt (u i) j)
  have h : Budget (fun i => traceCost s (u i)) := fun i =>
    le_add_of_nonneg_right (v i).budget
  have q (i : I) (j) (lt : j < n i) : 1 ≤ g i j := (v i j lt).bound
  apply Paid.amortized (n := n) (s := fun i => calcAt (u i)) (U := g)
    h q 1 _ Paid.input.snd.fst.fst Paid.input.snd.snd
  · let a := fun i : Tick n => ((u i.1,i.2.val),calcAt (u i.1) i.2.val)
    have z := Fixed.var (F := F) (X := (Sweep F × ℕ) × State F)
    have src := ((z.fst.fst.fst.pair (z.fst.fst.snd.fst.snd.get z.fst.snd)).pair
       z.snd).paid a (show Budget (fun i : Tick n => g i.1 i.2.val) from fun i => q _ _ i.2.isLt)
    exact src.seq (paid_step P hs _ (fun i => v _ _ i.2.isLt))
  · intro i;simp [g,n,traceCost,chargeAt]

end

end

/-! The running charge minus the amount already accounted for by
cursor motion, commits and flushes only increases by the test and query. -/
section
variable {u : Sweep F} {j l m d : ℕ}

def debit (s : ℝ) (u : Sweep F) (j : ℕ) :=
  chargeAt s u j - spent s u.1.2 u.1.1 (calcAt u j) - j

def Metered (s : ℝ) (u : Sweep F) (j l m : ℕ) :=
  debit s u l ≤ debit s u j + (20*(2*u.1.2+1):ℝ)*m

theorem Metered.refl : Metered s u j j 0 := by simp [Metered]

theorem Metered.trans (first : Metered s u j k m) (next : Metered s u k l n) :
    Metered s u j l (m+n) := by
  unfold Metered at *
  push_cast
  linarith

theorem Metered.one (live : running (attempt u j))
    (h : (check (attempt u j)).2 ≤ 20*(2*u.1.2+1)*m) :
    Metered s u j (j+1) m := by
  have h' : ((check (attempt u j)).2:ℝ) ≤ (20*(2*u.1.2+1):ℝ)*m := by exact_mod_cast h
  have w := balance s (attempt u j) live
  change stepFee s (attempt u j) + spent s u.1.2 u.1.1 (calcAt u j) =
    1+((check (attempt u j)).2:ℝ)+spent s u.1.2 u.1.1 (step (attempt u j)) at w
  unfold Metered debit
  rw [charge_more,more]
  push_cast
  linarith

theorem full (h : Safe u j) (endAt : u.1.2*u.1.2 ≤ (calcAt u j).1.1)
    (n m : ℕ) :
    Safe u (j+n) ∧ calcAt u (j+n) = calcAt u j ∧ Metered s u j (j+n) m := by
  have a : Safe u (j+n) ∧ calcAt u (j+n) = calcAt u j ∧ debit s u (j+n) = debit s u j := by
    induction n with
    | zero => exact ⟨h,rfl,rfl⟩
    | succ n ih =>
      have no : ¬running (attempt u (j+n)) := by
        change ¬ (calcAt u (j+n)).1.1 < u.1.2*u.1.2
        rw [ih.2.1];exact endAt.not_gt
      have no' := no
      unfold running at no'
      have eq : calcAt u (j+n+1) = calcAt u (j+n) := by
        rw [more,step,ite_eq_right no']
      refine ⟨ih.1.next (fun h => (no h).elim),eq.trans ih.2.1,?_⟩
      rw [Nat.add_succ,← ih.2.2]
      unfold debit
      rw [eq,charge_more,stepFee,ite_eq_right no']
      push_cast;ring
  exact ⟨a.1,a.2.1,by unfold Metered;rw [a.2.2];exact le_add_of_nonneg_right (by positivity)⟩

end

end NR53.Ladder
