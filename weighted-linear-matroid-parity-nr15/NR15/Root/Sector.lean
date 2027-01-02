import NR15.Root.ForJob

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Index
open NR53 NR15.DP NR15.Run Finset Flag.Symbol

variable {F : Type} [Field F] [DecidableEq F] {M N X Y D S T V : Finset ℕ}
  {i j k l n p q h : ℕ} {u v w : ℕ → ℕ} {a b d : Clan}

variable {g : Door} {W : Window}

variable {A B : Sites} {book : Book} {c : ℕ} {x : Page}

theorem Last.empty (n : ℕ) : Last ∅ n 0 :=
  ⟨fun e => False.elim (e rfl),by simp⟩

theorem Last.union (a : Last S n i) (b : Last T n j) : Last (S ∪ T) n (max i j) := by
  constructor
  · intro w
    rcases max_choice i j with h|h
    · rw [h] at w ⊢
      exact (a.found w).imp_left (fun t => mem_union_left _ t)
    rw [h] at w ⊢
    exact (b.found w).imp_left (fun t => mem_union_right _ t)
  intro k m d
  exact (mem_union.mp m).elim (fun t => le_max_of_le_left (a.later _ t d))
    (fun t => le_max_of_le_right (b.later _ t d))

/-- Active sites of a column use all ordinal positions in a black group or
a private support list for a black column. -/
abbrev Sector (F : Type) := ℕ × Mem ℕ × Mem F
def piece (A : Sites) (s : Sector F) (i : ℕ) :=
  if s.2.2 i = 0 then ∅ else A (s.2.1 i)
def coverage (A : Sites) (s : Sector F) (n : ℕ) :=
  (range n).biUnion (piece A s)
def Valid (M : Finset ℕ) (s : Sector F) :=
  ∀ i < s.1, s.2.2 i ≠ 0 → s.2.1 i ∈ M

theorem coverage_succ (A : Sites) (s : Sector F) (n : ℕ) :
    coverage A s (n+1) = coverage A s n ∪ piece A s n := by
  simp [coverage,range_add_one,union_comm]

abbrev Rotate (F : Type) := ℕ × Door × Sector F × ℕ × ℕ
abbrev Request (F : Type) := (Rotate F × ℕ) × Book × ℕ

def channel (r : Request F) := r.1.1.2.2.1.2.1 r.1.2
def ticket (r : Request F) : Scan :=
  (r.1.1.1,r.1.1.2.1,r.2.1 (channel r),r.1.1.2.2.2)
def update (x : Request F × Page × ℕ) : Book × ℕ :=
  (store x.1.2.1 (channel x.1) x.2.1,max x.1.2.2 x.2.2)

def issue (F : Type) [Field F] [DecidableEq F] : Job.Body F (Rotate F) (Book × ℕ) :=
  Job.toggle (fun x => decide (x.1.1.2.2.1.2.2 x.1.2 = 0)) (by circuit)
    (Job.step Prod.snd (by circuit))
    (((locate F).along ticket (by circuit)).seq (Job.step update (by circuit)))

variable {s : Sector F}
def args (h : ℕ) (g : Door) (s : Sector F) (p n : ℕ) : Rotate F := (h,g,s,p,n)

theorem Catalog.issue (q₀ : Catalog M A h v book c) (r : Valid M s) (i₀ : i < s.1)
    (r₀ : ∀ k ∈ M, Shows (A k) h g v) (p n k : ℕ) :
    ∃ y j t b, (Index.issue F).Runs ((args h g s p n,i),book,k) (y,max k j) t ∧
      Catalog M A h v y b ∧ Last ((piece A s i).filter fun l => v l ≠ p) n j ∧
      t + (h+1)*b ≤ (h+1)*(c+2) := by
  by_cases a : s.2.2 i = 0
  · refine ⟨book,0,1,c,Job.branch_true (decide_eq_true a) ⟨?_,by decide⟩,q₀,?_,by nlinarith⟩
    · simp
    simpa [piece,a] using Last.empty n
  have r' := r _ i₀ a
  obtain ⟨y,j,t,b,e,l,m,f⟩ := q₀.locate (F:=F) r' (r₀ _ r') p n
  refine ⟨_,j,t,b,Job.branch_false (decide_eq_false a) ⟨(_,y,j),⟨rfl,e⟩,
    ⟨rfl,(Index.locate F).pos e⟩⟩,l,?_,f⟩
  simpa [piece,a] using m

end NR15.Root.Index
