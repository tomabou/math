import NR15.Flag.Scatter

/-! Fill an ordered set of disjoint closed intervals in one scan.
A zero marker denotes no interval. Interval numbers are offset by
one, so no extra Boolean array is needed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Fill
open NR53 NR15.Run Finset Numerical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
    {n m i j k : ℕ} {lo hi : Mem ℕ}

structure Disjoint (m : ℕ) (lo hi : Mem ℕ) : Prop where
  length : ∀ j < m, lo j ≤ hi j
  sorted : ∀ j k, j < k → k < m → hi j < lo k

def starts (m : ℕ) (lo : Mem ℕ) := scatter m lo (fun j => j+1) (fun _ => 0)
def next (s hi : Mem ℕ) (i t : ℕ) :=
  if s i = 0 then (if i ≤ hi (t-1) then t else 0) else s i
def step (s hi : Mem ℕ) (i : ℕ) (v : Mem ℕ) :=
  store v i (next s hi i (v (i-1)))
def slots (m : ℕ) (lo hi : Mem ℕ) :=
  scan (fun _ => 0) (step (starts m lo) hi)

variable (a : Disjoint m lo hi)
include a

theorem Disjoint.unique (p : i < m) (q : j < m) (u : lo i ≤ hi j) (v : lo j ≤ hi i) :
    i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact ((a.sorted i j h q).not_ge v).elim
  · exact h
  exact ((a.sorted j i h p).not_ge u).elim

theorem at_start (g : j < m) : starts m lo (lo j) = j+1 := by
  refine scatter_on g ?_
  intro k q e
  exact congrArg Nat.succ (a.unique q g (e.symm.trans_le (a.length _ g))
    (e.trans_le (a.length _ q)))

theorem marker (i : ℕ) :
    starts m lo i = 0 ∨ ∃ j < m, lo j = i ∧ starts m lo i = j+1 := by
  by_cases b : ∃ j < m, lo j = i
  · obtain ⟨j,h,rfl⟩ := b
    exact Or.inr ⟨j,h,rfl,at_start a h⟩
  left
  exact scatter_off fun j p e => b ⟨j,p,e.symm⟩

theorem at_head (i j : ℕ) :
    slots m lo hi (i+1) i = j+1 ↔ j < m ∧ lo j ≤ i ∧ i ≤ hi j := by
  induction i with
  | zero =>
    change next (starts m lo) hi 0 0 = j+1 ↔ _
    rcases marker a 0 with h|⟨k,w,g,h⟩
    · have notHere (b : j < m) : lo j ≠ 0 := by
        intro v
        rw [← v,at_start a b] at h
        omega
      simp [next,h]
      omega
    have e : k = j ↔ j < m ∧ lo j ≤ 0 ∧ 0 ≤ hi j := by
      refine ⟨fun u => u ▸ ⟨w,g.le,Nat.zero_le _⟩,?_⟩
      rintro ⟨v,p,q⟩
      exact a.unique w v (by omega) (by omega)
    simpa [next,h] using e
  | succ i ih =>
    rw [show slots m lo hi (i+1+1) = step (starts m lo) hi (i+1)
          (slots m lo hi (i+1)) from rfl,step,store_same,Nat.add_sub_cancel]
    rcases marker a (i+1) with h|⟨k,w,g,h⟩
    · have notHere (b : j < m) : lo j ≠ i+1 := by
        intro v
        rw [← v,at_start a b] at h
        omega
      rw [next,ite_eq_left h]
      split
      next t =>
        constructor
        · intro q
          rw [q,Nat.add_sub_cancel] at t
          have := ih.mp q
          omega
        intro q; exact ih.mpr (by omega)
      next t =>
        constructor
        · omega
        intro q
        rw [ih.mpr (by omega),Nat.add_sub_cancel] at t
        omega
    have e : k = j ↔ j < m ∧ lo j ≤ i+1 ∧ i+1 ≤ hi j := by
      refine ⟨fun u => u ▸ ⟨w,g.le,g.ge.trans (a.length k w)⟩,?_⟩
      rintro ⟨v,p,q⟩
      exact a.unique w v (by omega) (p.trans (g.ge.trans (a.length _ w)))
    simpa [next,h] using e


theorem at_slot (g : i < n) :
    slots m lo hi n i = j+1 ↔ j < m ∧ lo j ≤ i ∧ i ≤ hi j := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases b : i = n
    · subst i; exact at_head a _ _
    exact (iff_of_eq (congrArg (· = j+1) (store_other _ _ b))).trans (ih (by omega))

omit a in
theorem paid_starts {a : ι → ℕ × Mem ℕ} (t : Budget T) (w : ∀ i, ((a i).1:ℝ) ≤ T i) :
    Paid F a (fun i => starts (a i).1 (a i).2) T :=
  pay_scatter Fixed.var.fst (show Fixed F (fun z : (ℕ × Mem ℕ) × ℕ => z.1.2 z.2) by circuit)
    (show Fixed F (fun z : (ℕ × Mem ℕ) × ℕ => z.2+1) by circuit)
    (show Fixed F (fun _ : ℕ × Mem ℕ => (fun _ : ℕ => 0)) by circuit) t w

abbrev Request := (ℕ × Mem ℕ) × ℕ × Mem ℕ
def result (x : Request) := slots x.1.1 x.1.2 x.2.2 x.2.1

omit a in
theorem paid_slots {a : ι → Request} (t : Budget T)
    (u : ∀ i, ((a i).1.1:ℝ) ≤ T i) (v : ∀ i, ((a i).2.1:ℝ) ≤ T i) :
    Paid F a (fun i => result (a i)) T := by
  have p := Paid.input.fst.seq (paid_starts (F:=F) (a:=fun i => (a i).1) t u)
  refine (p.pair Paid.input.snd).seq ?_
  exact NR15.Root.DNS.payScan Fixed.var.snd.fst
    (show Fixed F (fun _ : Mem ℕ × ℕ × Mem ℕ => fun _ : ℕ => 0) by circuit)
    (show Fixed F (fun z : ((Mem ℕ × ℕ × Mem ℕ) × ℕ) × Mem ℕ =>
      step z.1.1.1 z.1.1.2.2 z.1.2 z.2) by circuit) t v

end NR15.Flag.Fill
