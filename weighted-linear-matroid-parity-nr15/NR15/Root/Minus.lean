import NR15.Root.DeviceInstall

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

abbrev Form (F : Type) := Schema × Vault × Minus F

def delta (x : Form F) :=
  ((x.2.2,depth x.1 (ink x.2.2.1)),fun _ : ℕ => (0:F))

def result (x : Form F × Mem F) := made x.1.2.2 x.1.2.1.2.1 x.2

def operate (F : Type) [Field F] [DecidableEq F] : Job F (Form F) (Vault × Device F) :=
  Job.toggle (fun x => decide (x.2.2.2.2 = 0)) (by circuit)
    (Job.step (fun x => (x.2.1,x.2.2.1)) (by circuit)) <|
    ((diff F).along delta (by circuit)).seq <|
      ((install F).along (fun x => (x.1.1,x.1.2.1,result x)) (by circuit)).seq <|
        Job.step (fun x => (x.2,result x.1)) (by circuit)

def limit (y₁ y₂ : Device F) (ρ : F) :=
  if ρ = 0 then cut y₁ else min (cut y₁) (cut y₂)
def tail (y₁ y₂ : Device F) (ρ : F) :=
  if ρ = 0 then y₁ else if cut y₁ < cut y₂ then y₂ else y₁

def deltaVal (y₁ y₂ : Device F) (ρ : F) (σ : Schema) (i : ℕ) :=
  get σ y₁ i - ρ * get σ y₂ i
structure Blended (X D : Finset ℕ) (α : World) (σ : Schema) (y₁ y₂ : Device F)
    (ρ : F) (y : Device F) : Prop where
  ready : Private X D α σ y
  ink : Index.ink y = Index.ink y₁
  cut : Index.cut y = limit y₁ y₂ ρ
  base : Index.base y = Index.base y₁ - ρ * Index.base y₂
  match_ : ∀ i < Index.cut y, get σ y i = deltaVal y₁ y₂ ρ σ i

theorem limit_le (y₁ y₂ : Device F) (ρ : F) :
    limit y₁ y₂ ρ ≤ cut y₁ := by unfold limit; split; exact le_rfl; exact min_le_left ..

theorem tail_nz (y₁ y₂ : Device F) (ρ : F) (σ : Schema) (i : ℕ) (l : limit y₁ y₂ ρ ≤ i)
    (m : i ≠ 0) :
    get σ (tail y₁ y₂ ρ) i ≠ 0 ↔ deltaVal y₁ y₂ ρ σ i ≠ 0 := by
  unfold tail
  by_cases e : ρ = 0
  · simp [deltaVal,e]
  rw [ite_eq_right e]
  rw [limit,ite_eq_right e] at l
  simp only [deltaVal,get,ite_eq_right m]
  split_ifs <;> try omega
  all_goals simp_all [e]

theorem blended_ideal (p : Image X D α σ a₀ y₁) (m : Private X D β σ y)
    {b : Mem F} (s : y = made (y₁,y₂,ρ) j b)
    (q : ink y₁ = ink y₂) (e : ρ ≠ 0)
    (f : ∀ i < depth σ (ink y₁), b i = rowDiff (y₁,y₂,ρ) i) :
    Blended X D β σ y₁ y₂ ρ y := by
  subst y
  refine ⟨m,rfl,(ite_eq_right e).symm,rfl,?_⟩
  intro i l
  change i < min (Index.cut y₁) (Index.cut y₂) at l
  obtain ⟨l₁,l₂⟩ := lt_min_iff.mp l
  by_cases r : i = 0
  · subst i; simp [get,deltaVal,made,Index.base,basic,device]
  rw [deltaVal,get,ite_eq_right r,ite_eq_left (show i < cut (made (y₁,y₂,ρ) j b) from l),get,ite_eq_right r,ite_eq_left l₁,
    get,ite_eq_right r,ite_eq_left l₂]
  exact made_core (x₁:=(y₁,y₂,ρ)) q f (l₁.trans_le p.cut) j

end NR15.Root.Index
