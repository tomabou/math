import NR15.Root.Minus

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

def points (b : Bool) (ρ : F) := if ρ = 0 then 0 else b.toNat
def full (h : ℕ) (σ : Schema) := (h+1)*(3*width σ+1)

theorem rate_pos (h : ℕ) (σ : Schema) : 1 ≤ rate h σ := by unfold rate; nlinarith

theorem subtraction (g : Room N X D Z u h α f c) (t : Layout X D h α σ)
    (p : Image X D α σ a₀ y₁) (q : ρ ≠ 0 → ink y₁ = ink y₂) :
    ∃ β z y k b, Includes α β ∧
      (operate F).Runs (σ,f,y₁,y₂,ρ) (z,y) k ∧
      Room N X D Z u h β z b ∧ Blended X D β σ y₁ y₂ ρ y ∧
      k + charge h b ≤ rate h σ + full h σ * points (ink y₁) ρ + charge h c := by
  by_cases e : ρ = 0
  · refine ⟨α,f,y₁,1,c,.refl _,Job.branch_true (decide_eq_true e) ⟨rfl,by decide⟩,g,
      ⟨p.ready,rfl,?_,?_,?_⟩,?_⟩
    · simp [limit,e]
    · simp [e]
    · simp [deltaVal,e]
    have := rate_pos h σ
    omega
  obtain ⟨m,a,d⟩ := difference (y₁,y₂,ρ) (depth σ (ink y₁))
  let y := made (y₁,y₂,ρ) f.2.1 m
  obtain ⟨β,z,b,w,n,r,s,h'⟩ := t.install (y:=y) g rfl
  have u : ink y = ink y₁ := rfl
  rw [u] at n h'
  refine ⟨β,z,y,_,b,w,Job.branch_false (decide_eq_false e)
    ⟨(_,m),⟨rfl,a⟩,(_,z),⟨rfl,n⟩,⟨rfl,Nat.succ_pos _⟩⟩,
    r,blended_ideal p s (j:=f.2.1) rfl (q e) e d,?_⟩
  rw [points,ite_eq_right e,depth]
  unfold charge rate full
  cases v : ink y₁ <;> simp only [v,ite_true,Bool.false_eq_true,ite_false,Bool.toNat_false,Bool.toNat_true] at *
  all_goals nlinarith [Nat.mul_le_mul_left (h+1) h']

def truncate (x : Device F) (k : ℕ) : Device F :=
  device (ink x) (site x) (min k (cut x)) (base x) (table x)

theorem restrict_value (x : Device F) (σ : Schema) (k : ℕ) (m : i ≠ 0) :
    get σ (truncate x k) i = if i < k then get σ x i else 0 := by
  change (if i = 0 then base x else if i < min k (cut x) then core σ x i else 0) = _
  unfold get; split_ifs <;> first | rfl | omega

end NR15.Root.Index
