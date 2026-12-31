import NR53.InitLabWidthSearch
import NR53.DepthInitScan
import NR53.SparseBillSelect

/-! Each compressed interval contributes at most two distinct values of the stored predecessor pin. A monotone slot index separates the initial and interior values. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv.Initial.Width
open Finset Archive.Wide Branched.Refill.Fast Branched.Refill.Fast.Frozen
variable {F X Y : Type} [Field F] [DecidableEq F]
  {n m i j k t d r u v : ℕ} {b : Bank F} {s : Seed F} {G : Mem (Pile F)}
  {I : Type*} {T W : I → ℝ} {x : I → X}

def slots (b : Bank F) := 2*(b.1.2+1)
def slot (b : Bank F) (i j : ℕ) :=
  let k := which b i (j+1)
  2*k + if lower b i k < j+1 then 1 else 0

theorem slot_mono (b : Bank F) (i : ℕ) : Monotone (slot b i) := by
  intro j k h
  have y : which b i (j+1) ≤ which b i (k+1) := which_mono b i (Nat.succ_le_succ h)
  unfold slot
  dsimp only
  rcases y.eq_or_lt with a|a
  · rw [a]
    split_ifs <;> omega
  split_ifs <;> omega

theorem slot_lt (b : Bank F) (i j : ℕ) : slot b i j < slots b := by
  have h : which b i (j+1) ≤ b.1.2 :=
    (Bisect.spec (f:=testAt b i (j+1)) (n:=b.1.2) (by simp [testAt])).1
  unfold slot slots
  dsimp only
  split <;> omega

theorem same_pin (a : Primitive s n G) (u : i < n)
    (c : j < (G i).2.1-1) (d : k < (G i).2.1-1)
    (y : slot s.1.1 i j = slot s.1.1 i k) :
    ((G i).2.2 (j+1)).2.1 = ((G i).2.2 (k+1)).2.1 := by
  obtain ⟨e,_,f,h⟩ := a.cell i u (j+1) (by omega)
  have p := (a.cell i u (k+1) (by omega)).2.2.2
  unfold slot at y
  dsimp only at y
  have r : which s.1.1 i (j+1) = which s.1.1 i (k+1) := by
    split_ifs at y <;> omega
  rw [← r] at y p
  by_cases l : lower s.1.1 i (which s.1.1 i (j+1)) < j+1
  · have m : lower s.1.1 i (which s.1.1 i (j+1)) < k+1 := by
      rw [ite_eq_left l] at y
      split at y <;> omega
    rw [← a.reads i u,← a.reads i u]
    simp only [recordAt,Frozen.stack,ite_eq_left e,Frozen.full,Frozen.lookup,← r,
      initial_pin _ f l,initial_pin _ f m]
  have q : j = k := by
    rw [ite_eq_right l] at y
    split at y <;> omega
  rw [q]

/-! Two binary searches find the exact interval of each label, including empty intervals. Its length times a single value gives the original finite sum on that interval. -/
section

def wall (n : ℕ) (g : ℕ → ℕ) (k : ℕ) := Archive.cut n (fun j => !decide (g j < k))
def area (n : ℕ) (g f : ℕ → ℕ) (k : ℕ) :=
  (wall n g (k+1)-wall n g k)*f (wall n g k)

variable {g f : ℕ → ℕ}

theorem wall_split (h : Monotone g) (n k : ℕ) :
    Archive.Split n (fun j => !decide (g j < k)) (wall n g k) := by
  apply Archive.split_of_monotone
  intro i j a _ p
  simp only [Bool.not_eq_true',decide_eq_false_iff_not,not_lt] at p ⊢
  exact p.trans (h a)

theorem wall_before (h : Monotone g) (a : i < wall n g k) : g i < k := by
  simpa using (wall_split h n k).before i a

theorem wall_after (h : Monotone g) (a : wall n g k ≤ i) (e : i < n) : k ≤ g i := by
  simpa using (wall_split h n k).after i a e

theorem wall_step (h : Monotone g) (n k : ℕ) : wall n g k ≤ wall n g (k+1) := by
  by_contra! q
  have v := wall_before h q
  have a := wall_after h (le_refl (wall n g (k+1))) (q.trans_le (wall_split h n k).bound)
  omega

theorem wall_sum (h : Monotone g)
    (eq : ∀ i < n, ∀ j < n, g i = g j → f i = f j) (k : ℕ) :
    ∑ j ∈ range k, area n g f j = ∑ i ∈ range (wall n g k), f i := by
  induction k with
  | zero =>
    have e : wall n g 0 = 0 := Nat.eq_zero_of_not_pos (fun p => (Nat.not_lt_zero _) (wall_before h p))
    simp [e]
  | succ k ih =>
    let z := wall n g k
    let a := wall n g (k+1)
    have y : z ≤ a := wall_step h n k
    have q : a ≤ n := (wall_split h n (k+1)).bound
    have t (j) (l : z ≤ j) (r : j < a) : g j = k :=
      Nat.le_antisymm (Nat.le_of_lt_succ (wall_before h r)) (wall_after h l (r.trans_le q))
    have b : area n g f k = ∑ i ∈ range (a-z), f (z+i) := by
      calc
        _ = ∑ _i ∈ range (a-z), f z := by simp only [sum_const,card_range,smul_eq_mul];rfl
        _ = _ := by
          apply sum_congr rfl
          intro i l
          have u := mem_range.mp l
          exact eq z (by omega) (z+i) (by omega) ((t z le_rfl (by omega)).trans
            (t (z+i) (by omega) (by omega)).symm)
    rw [sum_range_succ,ih,b,← sum_range_add]
    exact congrArg (fun n => ∑ i ∈ range n, f i) (Nat.add_sub_of_le y)

theorem exact_sum (h : Monotone g)
    (eq : ∀ i < n, ∀ j < n, g i = g j → f i = f j)
    (l : ∀ i < n, g i < k) :
    ∑ j ∈ range k, area n g f j = ∑ i ∈ range n, f i := by
  have y := wall_split h n k
  have q : wall n g k = n := by
    apply y.bound.antisymm
    by_contra! v
    exact (l _ v).not_ge (wall_after h le_rfl v)
  rw [wall_sum h eq,q]

end

/-! Compute the number of pivot records without traversing long shared paths on every axis. Sum compressed lengths first and test the visible pin once per axis. -/
section
open Phys Phys.Uncut Phys.Uncut.Timeline Phys.Uncut.Timeline.Track

abbrev Args (F : Type) := (ℕ × Mem ℕ) × Mem (Pile F) × Bank F

def args (z : Launch F × Seed F) : Args F :=
  ((z.1.1.2.1,z.1.2.1.1.1.1.1.2.1),z.1.2.1.2,z.2.1.1)

def lengthAt (p : Args F) (i : ℕ) := (p.2.1 i).2.1-1
def indicator (p : Args F) (i j : ℕ) :=
  if ((p.2.1 i).2.2 (j+1)).2.1 = i then 1 else (0:ℕ)
def headCount (p : Args F) (i : ℕ) :=
  if 0 < (p.2.1 i).2.1 ∧ p.1.2 i = i then 1 else (0:ℕ)
def cellCount (p : Args F) (i : ℕ) := area (lengthAt p i) (slot p.2.2 i) (indicator p i)
def axisCount (p : Args F) (i : ℕ) :=
  ∑ k ∈ range (slots p.2.2), cellCount p i k
def extent (p : Args F) := min p.1.1 p.2.2.1.1
def total (p : Args F) :=
  (∑ i ∈ range (extent p), axisCount p i) + ∑ i ∈ range p.1.1, headCount p i

variable {p : Args F} {a : Track F}

theorem pins_axis (r : Primitive s p.1.1 p.2.1) (e : p.2.2 = s.1.1) (u : i < p.1.1) :
    axisCount p i = Pile.oldPins (p.2.1 i) i := by
  apply exact_sum (g:=slot p.2.2 i) (f:=indicator p i) (n:=lengthAt p i)
    (slot_mono _ _) _ (fun j _ => slot_lt _ _ _)
  intro j h k v l
  rw [e] at l
  simp only [indicator,same_pin r u h v l]

theorem pins_all (r : Primitive s p.1.1 p.2.1) (e : p.2.2 = s.1.1) :
    total p = ∑ i ∈ range p.1.1, Pile.leads (p.2.1 i) i (p.1.2 i) := by
  unfold total
  simp only [Pile.leads,sum_add_distrib]
  apply congrArg (· + ∑ i ∈ range p.1.1, headCount p i)
  have y : extent p ≤ p.1.1 := min_le_left _ _
  refine (sum_congr rfl (fun i h => pins_axis r e ((mem_range.mp h).trans_le y))).trans ?_
  apply sum_subset (range_mono y)
  intro i v h
  have j := mem_range.mp v
  have d : ¬i < min p.1.1 s.1.1.1.1 := by
    rw [← e]
    exact mt mem_range.mpr h
  have g : (p.2.1 i).2.1 = 0 := Nat.eq_zero_of_not_pos fun l =>
    d (lt_min j (r.cell i j 0 l).1)
  simp [Pile.oldPins,g]

theorem mass_eq (h : Primitive s a.wide (thin a.start).2) :
    total (args (a.launch,s)) = Cruise.initialMass a := by
  let p := args (a.launch,s)
  rw [pins_all (p:=p) h rfl,← Fin.sum_univ_eq_sum_range]
  rfl

end

end NR53.Front.Look.ScanEnv.Initial.Width
