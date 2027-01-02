import NR53.RelayToward
import NR53.RelayBoundary
import NR53.ActivityBound

/-! Clock operations may be interleaved with arbitrary queries. Between two jumps, starts are exactly the newly falling axes, provided temporary tentative states do not trigger updates. -/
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
variable {b : Bool} {s₀ : Status}

section
variable {Y : Finset ℕ}

theorem Valid.missing (v : Valid b₀ ops board ref w n)
    (a : i ≤ j) (d : j ≤ n)
    (f : ∀ t, i ≤ t → t < j → Toward (ops t) b Y) :
    starts ops b j + #(Y \ falling (boot b₀).1 b (model b₀ ops ref j)) =
      starts ops b i + #(Y \ falling (boot b₀).1 b (model b₀ ops ref i)) := by
  induction j, a using Nat.le_induction with
  | base => rfl
  | succ j a ih =>
    have m := (v j d).missing (f j a (Nat.lt_succ_self j))
    have t := ih (by omega) (fun t h l => f t h (by omega))
    rw [← t,starts,sum_range_succ,add_assoc]
    exact congrArg (fun k => (∑ t ∈ Finset.range j, beginOne (ops t) b) + k) m

theorem Valid.at_jump (v : Valid b₀ ops board ref w n)
    (a : i ≤ j) (d : j < n) (r : tag (ops j) = 2)
    (f : ∀ t, i ≤ t → t < j → Toward (ops t) b (expected (boot b₀).1 b (ref j))) :
    starts ops b (j+1) = starts ops b i +
      #(expected (boot b₀).1 b (ref j) \ falling (boot b₀).1 b (model b₀ ops ref i)) := by
  have m := v.missing a d.le f
  rw [(v j d).fixed r,sdiff_self,show #(⊥ : Finset ℕ) = 0 from rfl,add_zero] at m
  rw [starts,sum_range_succ,show beginOne (ops j) b = 0 by simp [beginOne,r],add_zero]
  exact m

theorem following (r : tag (ops j) = 2) :
    falling (boot b₀).1 b (model b₀ ops ref (j+1)) = expected (boot b₀).1 b (ref j) := by
  change falling _ _ (after (model b₀ ops ref j) (ops j) (ref j)) = _
  simp only [after,r,show (2:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 1 by decide,↓reduceIte]
  rfl

end

/-! Relate the two projections of a clock job to the physical row side, including the extra source, and the full second axis array. -/
section
open Front
variable {y₀ : Cabinet F} {Y : Finset ℕ} {M : Finset (Fin n)} {A : Fin n → Prop}

def keysOf (M : Finset (Fin n)) (A : Fin n → Prop) :=
  open scoped Classical in
  (M.filter A).image Fin.val

theorem keys_iff {i : Fin n} : i.val ∈ keysOf M A ↔ i ∈ M ∧ A i := by
  classical
  simp [keysOf,Fin.val_injective.eq_iff]

theorem delta_count (M : Finset (Fin n)) (A : Fin n → Prop) (y : Cabinet F) :
    #(keysOf M (moving y) \ keysOf M A) = incoming M A y := by
  classical
  have d : keysOf M (moving y) \ keysOf M A =
      (M.filter fun i => ¬A i ∧ moving y i).image Fin.val := by
    ext k
    rw [mem_sdiff]
    constructor
    · rintro ⟨e,v⟩
      obtain ⟨i,g,rfl⟩ := mem_image.mp e
      rw [keys_iff] at v
      obtain ⟨r,h⟩ := mem_filter.mp g
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨r,fun t => v ⟨r,t⟩,h⟩,rfl⟩
    · intro e
      obtain ⟨i,g,rfl⟩ := mem_image.mp e
      obtain ⟨r,t,h⟩ := mem_filter.mp g
      rw [keys_iff,keys_iff]
      exact ⟨⟨r,h⟩,fun y => t y.2⟩
  rw [d,card_image_of_injective _ Fin.val_injective]
  rfl

theorem inside_keys {k : ℕ} (g : k ∈ keysOf (small n m) A) : k < m := by
  classical
  obtain ⟨i,t,rfl⟩ := mem_image.mp g
  exact (mem_filter.mp (mem_filter.mp t).1).2

theorem source_change (m : ℕ) (A : Fin n → Prop) (y : Cabinet F) :
    #(insert m (keysOf (small n m) (moving y)) \ insert m (keysOf (small n m) A)) =
      incoming (small n m) A y := by
  have e : insert m (keysOf (small n m) (moving y)) \ insert m (keysOf (small n m) A) =
      keysOf (small n m) (moving y) \ keysOf (small n m) A := by
    ext j
    by_cases l : j = m
    · have u : m ∉ keysOf (small n m) (moving y) := fun g => (inside_keys g).ne rfl
      simp [l,u]
    · simp [l]
  rw [e,delta_count]

/-! The appended source is a single permanently active row. Over the other coordinates the negative clock slopes are exactly those computed by the actual scan. -/
section
variable {N : ℕ}

def selection (n m : ℕ) (b : Bool) :=
  if b then small n m else (univ : Finset (Fin n))

def sideKeys (b : Bool) (m : ℕ) (A : Fin n → Prop) :=
  if b then insert m (keysOf (small n m) A) else keysOf univ A

theorem diff_keys (A : Fin n → Prop) (y : Cabinet F) :
    #(sideKeys b m (moving y : Fin n → Prop) \ sideKeys b m A) =
      incoming (selection n m b) A y := by
  cases b
  · exact delta_count .. 
  · exact source_change ..

theorem keys_expected (s : shape u (armed y₀))
    (l : y₀.1.1.1.1.1.1 = n) (d : y₀.1.1.1.1.1.2 ≤ n) (b : Bool) :
    expected u b (armed y₀) = sideKeys b y₀.1.1.1.1.1.2 (moving y₀ : Fin n → Prop) := by
  have a : sources u true = y₀.1.1.1.1.1.2+1 := s.1
  have c : sources u false = n := s.2.trans l
  ext i
  rw [expected,mem_filter,mem_range]
  by_cases h : i < n
  · let j : Fin n := ⟨i,h⟩
    change _ ↔ j.val ∈ sideKeys b _ _
    cases b
    · rw [sideKeys,ite_eq_right (by decide),keys_iff,c]
      simp [h,moving,j,frontSpeed,contact,travel]
    · rw [sideKeys,ite_eq_left rfl,mem_insert,keys_iff,a]
      change _ ∧ (if true = true ∧ i = y₀.1.1.1.1.1.2 then (-1:ℤ)
        else rateAt (contact y₀) i) = -1 ↔ _
      simp only [small,mem_filter,mem_univ,true_and,moving,j]
      split <;> grind
  have o (M : Finset (Fin n)) : i ∉ keysOf M (moving y₀) := by
    intro p
    obtain ⟨j,_,rfl⟩ := mem_image.mp p
    exact h j.isLt
  cases b
  · simp [sideKeys,c,h,o]
  rw [sideKeys,ite_eq_left rfl,mem_insert,a]
  change _ ∧ (if true = true ∧ i = y₀.1.1.1.1.1.2 then (-1:ℤ)
    else rateAt (contact y₀) i) = -1 ↔ _
  simp only [o,or_false,true_and]
  split <;> omega

/-! Match the jump instructions, and only those instructions, to successive positive intervals. The other operations may be adaptive. The last segment may finish with any number of quotes or inactive adjustments. -/
inductive Trace (u : Plan) (ops : Mem Order) (ref : Mem (Drive F)) :
    Cabinet F → ℕ → ℕ → ℕ → Prop
  | done {x : Cabinet F} {i N : ℕ} (le : i ≤ N)
      (last : ∀ t, i ≤ t → t < N → tag (ops t) ≠ 1 ∧ tag (ops t) ≠ 2) :
      Trace u ops ref x i N 0
  | more {x : Cabinet F} {i j N k : ℕ} (step : 0 < leftTime x)
      (low : i ≤ j) (high : j < N) (go : tag (ops j) = 2) (use : ref j = armed x)
      (updates : ∀ t, i ≤ t → t < j → tag (ops t) ≠ 2 ∧
        ∀ b, Toward (ops t) b (expected u b (ref j)))
      (rest : Trace u ops ref (hopBack x) (j+1) N k) :
      Trace u ops ref x i N (k+1)

theorem done_starts (a : i ≤ N) (l : ∀ t, i ≤ t → t < N → tag (ops t) ≠ 1 ∧ tag (ops t) ≠ 2) :
    starts ops b N = starts ops b i := by
  induction N,a using Nat.le_induction with
  | base => rfl
  | succ j h ih =>
    have r := (l j h (Nat.lt_succ_self _)).1
    rw [starts,sum_range_succ,show beginOne (ops j) b = 0 by simp [beginOne,r],add_zero]
    exact ih (fun _ t y => l _ t (by omega))

theorem gap (M S L : Finset ℕ) :
    #(M \ L) ≤ #(M \ S) + #(S \ L) := by
  have t : M \ L ⊆ (M \ S) ∪ (S \ L) := by
    intro i h;simp only [mem_sdiff,mem_union] at *;tauto
  exact (card_le_card t).trans (card_union_le ..)

/-! Project the physical instruction count onto the logical maximal decreasing intervals. The only possible extra initial registration is the source. -/
theorem Trace.project (t : Trace (boot b₀).1 ops ref y₀ i N k)
    (v : Valid b₀ ops board ref w N)
    (s : shape (boot b₀).1 (armed y₀)) (l : y₀.1.1.1.1.1.1 = n)
    (d : y₀.1.1.1.1.1.2 ≤ n) (A : Fin n → Prop) (b : Bool) :
    starts ops b N ≤ starts ops b i +
      intervals (selection n y₀.1.1.1.1.1.2 b) A y₀ k +
      #(sideKeys b y₀.1.1.1.1.1.2 A \ falling (boot b₀).1 b (model b₀ ops ref i)) := by
  induction t generalizing A with
  | done r y =>
    rw [done_starts r y,intervals,add_zero];exact Nat.le_add_right _ _
  | @more x i j N k pos low hi go used updates rest ih =>
    have r := ih v s l d (moving x)
    have e := v.at_jump (b:=b) low hi go (fun t a h => (updates t a h).2 b)
    have w : expected (boot b₀).1 b (ref j) =
        sideKeys b x.1.1.1.1.1.2 (moving x : Fin n → Prop) := by
      rw [used]; exact keys_expected s l d b
    rw [w] at e
    rw [following go,w] at r
    let m := x.1.1.1.1.1.2
    change starts ops b N ≤ starts ops b (j+1) +
      intervals (selection n m b) (moving x) (hopBack x) k +
        #(sideKeys b m (moving x : Fin n → Prop) \ sideKeys b m (moving x : Fin n → Prop)) at r
    rw [sdiff_self,show #(⊥ : Finset ℕ) = 0 from rfl,add_zero] at r
    have g := gap (sideKeys b m (moving x : Fin n → Prop)) (sideKeys b m A)
      (falling (boot b₀).1 b (model b₀ ops ref i))
    rw [diff_keys] at g
    rw [intervals,ite_eq_right pos.ne']
    dsimp only [m] at g r
    omega

theorem Trace.starts_le (t : Trace (boot b₀).1 ops ref y₀ 0 N k)
    (v : Valid b₀ ops board ref w N)
    (s : shape (boot b₀).1 (armed y₀)) (l : y₀.1.1.1.1.1.1 = n)
    (d : y₀.1.1.1.1.1.2 ≤ n) (b : Bool) :
    starts ops b N ≤ intervals (selection n y₀.1.1.1.1.1.2 b) (fun _ => False) y₀ k +
      if b then 1 else 0 := by
  have r := t.project v s l d (fun _ => False) b
  have e : starts ops b 0 = 0 := by simp [starts]
  rw [e,zero_add] at r
  refine r.trans (Nat.add_le_add le_rfl ?_)
  apply card_le_card (sdiff_subset) |>.trans
  cases b <;> simp [sideKeys,keysOf]

/-! The rectangle in the total charge is now derived from the actual ordered traversal. No activation count or bound on the number of clock orders is supplied by the client. -/
section
open Skew Skew.Hubs Phys.Bands
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {part : H → Wedge.FamilyOut F (Fin n)}

theorem Trace.activity (t : Trace (boot b₀).1 ops ref y₀ 0 N k)
    (v : Valid b₀ ops board ref w N) (s : shape (boot b₀).1 (armed y₀))
    (d : Stacked R y₀ part) (o : Ordered n y₀) :
    starts ops true N ≤ 18 * rows (boot b₀).1 ∧ starts ops false N ≤ 18 * cols (boot b₀).1 := by
  have m := d.root.data
  obtain ⟨a,b⟩ := d.activity o k
  have e (b) := t.starts_le v s m.length m.bound b
  constructor
  · have y : rows (boot b₀).1 = y₀.1.1.1.1.1.2+1 := s.1
    rw [y]
    exact (e true).trans ((Nat.add_le_add a le_rfl).trans (by simp))
  · have y : cols (boot b₀).1 = n := s.2.trans m.length
    rw [y];exact (e false).trans ((Nat.add_le_add b le_rfl).trans_eq (Nat.add_zero _))

theorem Trace.span (t : Trace (boot b₀).1 ops ref y₀ 0 N k)
    (v : Valid b₀ ops board ref w N) (s : shape (boot b₀).1 (armed y₀))
    (d : Stacked R y₀ part) (o : Ordered n y₀) :
    Relay.span (boot b₀).1 ops N ≤ N + 144*area (boot b₀).1 := by
  obtain ⟨a,b⟩ := t.activity v s d o
  have z := (initial b₀).small
  have l : width (boot b₀).1 true ≤ 2*(cols (boot b₀).1 + 2) := z true
  have r : width (boot b₀).1 false ≤ 2*(rows (boot b₀).1 + 2) := z false
  have h := v.edges_le.trans (Nat.mul_le_mul_left 2 a)
  have g := v.edges_le.trans (Nat.mul_le_mul_left 2 b)
  refine Nat.add_le_add le_rfl ((Nat.add_le_add (Nat.mul_le_mul h l) (Nat.mul_le_mul g r)).trans ?_)
  unfold area
  nlinarith

theorem Trace.invoice (t : Trace (boot b₀).1 ops ref y₀ 0 N k)
    (v : Valid b₀ ops board ref w N) (s : shape (boot b₀).1 (armed y₀))
    (d : Stacked R y₀ part) (o : Ordered n y₀) :
    Relay.invoice c w (boot b₀).1 ops N ≤
      (c+1)*(N+144*area (boot b₀).1)*tariff (boot b₀).1 w :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (t.span v s d o))

end

end

end

end NR53.Alarm.Relay
