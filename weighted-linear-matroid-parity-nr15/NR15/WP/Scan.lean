import NR15.DP.Accounts
import NR15.Run.LedgerData
import NR15.Run.Output
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


/-- A scatter pass over any list of row addresses. Only nonzero
coefficients need addresses. Zero means no first/last position. -/
abbrev Vector (F : Type) := (ℕ × ℕ) × Mem F
def lo (v : Vector F) := v.1.1
def hi (v : Vector F) := v.1.2
def vec (v : Vector F) := v.2
def empty (F : Type) [Field F] : Vector F := ((0,0),fun _ => 0)

def first (a i : ℕ) := if a = 0 then i+1 else min a (i+1)
def add (v : Vector F) (i : ℕ) (x : F) : Vector F :=
  if x = 0 then v else ((first (lo v) i,max (hi v) (i+1)),store (vec v) i x)

def collect (s : ℕ → ℕ) (a : ℕ → F) : ℕ → Vector F
  | 0 => empty F
  | n+1 => add (collect s a n) (s n) (a n)

structure Data (v : Vector F) (c : Col F) : Prop where
  cells : vec v = c
  small : ∀ i, c i ≠ 0 → lo v ≤ i+1
  large : ∀ i, c i ≠ 0 → i+1 ≤ hi v
  low : (lo v = 0 ∧ ∀ i, c i = 0) ∨ (0 < lo v ∧ c (lo v-1) ≠ 0)
  high : (hi v = 0 ∧ ∀ i, c i = 0) ∨ (0 < hi v ∧ c (hi v-1) ≠ 0)

theorem start : Data (empty F) 0 :=
  ⟨rfl,fun _ _ => Nat.zero_le _,fun _ h => False.elim (h rfl),.inl ⟨rfl,fun _ => rfl⟩,
    .inl ⟨rfl,fun _ => rfl⟩⟩

variable {z : Vector F}

theorem Data.put (g : Data z c) (p : x ≠ 0) (i : ℕ) :
    Data (add z i x) (store c i x) := by
  have self : store c i x i ≠ 0 := by simp [p]
  have u (j : ℕ) (v : c j ≠ 0) : store c i x j ≠ 0 := by
    by_cases m : j = i
    · exact m ▸ self
    simp [store,m,v]
  simp only [add,ite_eq_right p]
  refine ⟨by simp [vec] at *; exact congrArg (fun c => store c i x) g.cells,?_,?_,?_,?_⟩
  · intro j q
    change first (lo z) i ≤ j+1
    unfold first
    by_cases e : j = i
    · subst j; split <;> omega
    have t : c j ≠ 0 := by simpa [store,e] using q
    split
    next m => exact False.elim (by
      rcases g.low with ⟨_,h⟩|h
      · exact t (h _)
      all_goals omega)
    exact (min_le_left _ _).trans (g.small j t)
  · intro j q
    by_cases e : j = i
    · subst j; exact le_max_right _ _
    exact (g.large j (by simpa [store,e] using q)).trans (le_max_left _ _)
  · right
    change 0 < first (lo z) i ∧ store c i x (first (lo z) i-1) ≠ 0
    unfold first
    rcases g.low with ⟨e,_⟩|⟨e,v⟩
    · simp [e,p]
    rw [ite_eq_right (Nat.ne_of_gt e)]
    rcases le_total (lo z) (i+1) with h|h
    · rw [min_eq_left h]; exact ⟨e,u _ v⟩
    rw [min_eq_right h]; exact ⟨by omega,self⟩
  right
  change 0 < max (hi z) (i+1) ∧ store c i x (max (hi z) (i+1)-1) ≠ 0
  refine ⟨by omega,?_⟩
  rcases le_total (hi z) (i+1) with h|h
  · rw [max_eq_right h]; exact self
  rw [max_eq_left h]
  exact u _ (g.high.resolve_left (by omega)).2

end NR15.WP
