import NR15.Root.HeadDelta

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Index
open NR53 NR15.DP NR15.Run Finset Flag.Symbol

variable {F : Type} [Field F] [DecidableEq F] {M N X Y D S T V : Finset ℕ}
  {i j k l n p q h : ℕ} {u v w : ℕ → ℕ} {a b d : Clan}

variable {g : Door} {W : Window}

variable  {book : Book} {c : ℕ} 


variable {α β γ : World} {Z Z' : Finset ℕ} {r : Bag} {o : Info} {f : Vault}

variable {σ : Schema} {y y₁ y₂ : Device F} {a₀ b₀ : Col F} {ρ : F} {δ : Bool}

variable {A : Columns F} {links : Mem ℕ} {mark : DNS.Book} {P Q : Finset ℕ}

open Flag.Symbol.Sheet
variable {x x₀ x₁ x₂ : Sheet F} {L M₀ H₀ : Log F} {t : Tag F} {e : Hint F}

variable {r₀ r₁ r₂ : Stock F}

variable (p₀ : Fit X D σ h α x r₀ i j P Q)
include p₀

variable (z₀ : Blended X D α σ (units r₀ (x.link i)) (units r₀ (x.link j)) ρ y)
    (q₀ : PairPeak X (hi X x i j) (lo x j) k)
    (t₀ : lo x j k ≠ 0) (v₀ : hi X x i j k = ρ * lo x j k)
include z₀ q₀ t₀ v₀

theorem Fit.val (m : l ≠ 0) (u : l < k) :
    get σ (truncate y k) l =
      deltaVal (units r₀ (x.link i)) (units r₀ (x.link j)) ρ σ l := by
  rw [restrict_value _ _ _ m,ite_eq_left u]
  by_cases h : l < cut y
  · exact z₀.match_ _ h
  have s : ρ = 0 := by
    by_contra e
    rcases p₀.truncated z₀ q₀ t₀ v₀ e with w|w <;> omega
  have v := z₀.cut
  rw [Index.limit,ite_eq_left s] at v
  simp [get,deltaVal,m,h,s,show ¬l < cut (units r₀ (x.link i)) by omega]

omit q₀ t₀ v₀ in
theorem Fit.base : Index.base y = residue X x i j ρ 0 := by
  have n : 0 ∉ cell X x.link (x.link j) :=
    fun w => p₀.frame.no false (mem_cell.mp w).1
  rw [z₀.base,p₀.image₁.start,p₀.image₂.start]
  simp only [residue,hi,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,outside n]

omit z₀ v₀ in
theorem Fit.hidden (l : ℕ) (m : l < k) :
    l ∉ cell X x.link (x.link j) := by
  intro e
  have d := p₀.appeal.good.2.representative p₀.appeal.early e
  rw [p₀.appeal.rightmost.fixed] at d
  have s : k ≠ 0 := by omega
  exact t₀ (p₀.appeal.good.1.upper _ p₀.appeal.early _
    ((mem_insert.mp q₀.row).resolve_left s) (d.trans m.le))

theorem Fit.res (l : ℕ) (m : l ∈ X) :
    get σ (truncate y k) l = residue X x i j ρ l := by
  have z := p₀.frame.void (δ:=false) m
  by_cases e : l < k
  · rw [p₀.val z₀ q₀ t₀ v₀ z e,deltaVal,
      p₀.image₁.applies false _ m,p₀.image₂.applies false _ m]
    simp only [residue,hi,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,outside (p₀.hidden q₀ t₀ _ e)]
  rw [restrict_value _ _ _ z,ite_eq_right e]
  exact ((Aim.subtract q₀.ends q₀.row t₀ v₀).zero l (mem_insert_of_mem m) (not_lt.mp e)).symm

theorem Fit.loan_image (m : k ≠ 0) :
    Image X D α σ (x.clip i j k ρ) (truncate y k) := by
  have p := (self_image z₀.ready (z₀.cut_lt p₀.image₁.cut)).truncated k
  refine ⟨p.cut,p.ready,?_,?_⟩
  · change Index.base y = _
    rw [z₀.base,p₀.image₁.start,p₀.image₂.start,clip,ite_eq_left (Nat.pos_of_ne_zero m)]
    rfl
  intro d l q
  have u := p₀.frame.void q
  by_cases e : l < k
  · rw [p₀.val z₀ q₀ t₀ v₀ u e,deltaVal,p₀.image₁.applies d _ q,
      p₀.image₂.applies d _ q,clip,ite_eq_left e]
    rfl
  rw [restrict_value _ _ _ u,ite_eq_right e,clip,ite_eq_right e]

end NR15.Root.Index
