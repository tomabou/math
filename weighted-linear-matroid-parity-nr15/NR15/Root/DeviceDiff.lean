import NR15.Root.DeviceQuery

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Index
open NR53 NR15.DP NR15.Run Finset Flag.Symbol

variable {F : Type} [Field F] [DecidableEq F] {M N X Y D S T V : Finset ℕ}
  {i j k l n p q h : ℕ} {u v w : ℕ → ℕ} {a b d : Clan}

variable {g : Door} {W : Window}

variable {A B : Sites} {book : Book} {c : ℕ} {x : Page}

variable {s : Sector F}

variable {α β γ : World} {Z Z' : Finset ℕ} {r : Bag} {o : Info} {f : Vault}

variable {σ : Schema} {y y₁ y₂ : Device F} {a₀ b₀ : Col F} {ρ : F} {δ : Bool}

abbrev Minus (F : Type) := Device F × Device F × F
def rowDiff (x : Minus F) (i : ℕ) :=
  table x.1 i - x.2.2 * table x.2.1 i
def subtract (x : (Minus F × ℕ) × Mem F) := store x.2 x.1.2 (rowDiff x.1.1 x.1.2)
def diff (F : Type) [Field F] [DecidableEq F] :=
  (Job.step (F:=F) (subtract (F:=F)) (by circuit)).cycle

def depth (σ : Schema) (b : Bool) := if b then width σ else count σ

theorem difference (x : Minus F) (n : ℕ) :
    ∃ r, (diff F).Runs ((x,n),fun _ => 0) r (n+1) ∧ ∀ i < n, r i = rowDiff x i := by
  let b := Job.step (F:=F) (subtract (F:=F)) (by circuit)
  suffices ∃ r, Job.Trace b x (fun _ => 0) n r (n+1) ∧ ∀ i < n, r i = rowDiff x i by
    obtain ⟨r,u,m⟩ := this
    exact ⟨_,u.run,m⟩
  induction n with
  | zero => exact ⟨_,.nil,by simp⟩
  | succ n ih =>
    obtain ⟨r,t,m⟩ := ih
    refine ⟨_,t.push (show b.Runs ((x,n),r) (store r n (rowDiff x n)) 1 from
      ⟨rfl,by decide⟩),?_⟩
    intro i q
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ q) with a|a
    · subst i; simp
    simp [store,a.ne,m i a]

def basic (x : Minus F) := base x.1 - x.2.2 * base x.2.1
def made (x : Minus F) (j : ℕ) (r : Mem F) :=
  device (ink x.1) j (min (cut x.1) (cut x.2.1)) (basic x) r

variable {x₁ : Minus F} {m : Mem F}
theorem made_core (q : ink x₁.1 = ink x₁.2.1) (e : ∀ i < depth σ (ink x₁.1),
      m i = rowDiff x₁ i) (l : i < width σ) (j : ℕ) :
    core σ (made x₁ j m) i = core σ x₁.1 i - x₁.2.2 * core σ x₁.2.1 i := by
  change (if ink x₁.1 then m i else if group σ i < count σ then m (group σ i) else 0) = _
  simp only [core,← q]
  split
  next a => exact e _ (by rwa [depth,ite_eq_left a])
  next a =>
    split
    next w => exact e _ (by rwa [depth,ite_eq_right a])
    simp

end NR15.Root.Index
