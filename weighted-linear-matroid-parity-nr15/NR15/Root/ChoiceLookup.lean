import NR15.Root.AlertRun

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

variable {z : Twins F} {pred : ℕ → Prop} {out : ℕ → Finset ℕ}

variable {voice : Voice F} {u₀ u₁ u₂ : Plot F}

variable (j₀ : Judgment X D σ h α x r₀ i j P Q k y l)
include j₀

theorem Judgment.tails (s₀ : Level X x i j k ρ) (m : p ∈ D) :
    foundAt σ (y,tail (units r₀ (x.link i)) (units r₀ (x.link j)) ρ)
      true k p ↔ residue X x i j ρ p ≠ 0 := by
  let y₁ := units r₀ (x.link i)
  let y₂ := units r₀ (x.link j)
  have e : deltaVal y₁ y₂ ρ σ p = residue X x i j ρ p := by
    have a := j₀.start.image₁.applies true _ m
    have b := j₀.start.image₂.applies true _ m
    have n : p ∉ cell X x.link (x.link j) :=
      fun w => disjoint_left.mp j₀.start.disj (mem_cell.mp w).1 m
    simp [deltaVal,y₁,y₂,a,b,residue,hi,outside n]
  rw [← e]
  change get σ (if p < cut y then y else tail y₁ y₂ ρ) p ≠ 0 ↔ _
  split
  next l => rw [(j₀.line s₀).match_ _ l]
  next l =>
    apply tail_nz
    · rw [← (j₀.line s₀).cut]; exact not_lt.mp l
    exact j₀.start.frame.void (δ:=true) m

theorem Judgment.search_quiet (s₀ : Level X x i j k ρ) :
    Search X D σ h α (y,tail (units r₀ (x.link i)) (units r₀ (x.link j)) ρ)
      true k x.live (fun p => residue X x i j ρ p ≠ 0) := by
  refine ⟨j₀.start.frame,⟨j₀.blend.ready,j₀.blend.cut_lt j₀.start.image₁.cut⟩,
    ?_,j₀.start.below,fun _ m => j₀.tails s₀ (j₀.start.below m)⟩
  unfold tail
  split_ifs
  · exact j₀.start.image₁.fresh
  · exact j₀.start.image₂.fresh
  exact j₀.start.image₁.fresh

theorem Judgment.search_direct :
    Search X D σ h α (units r₀ (x.link i),units r₀ (x.link j))
      false k x.live (touched (hi X x i j) (lo x j) k) := by
  refine ⟨j₀.start.frame,j₀.start.image₁.fresh,j₀.start.image₂.fresh,j₀.start.below,?_⟩
  intro p m
  have l := j₀.start.below m
  have n : p ∉ cell X x.link (x.link j) :=
    fun w => disjoint_left.mp j₀.start.disj (mem_cell.mp w).1 l
  simp [foundAt,touched,j₀.start.image₁.applies true _ l,j₀.start.image₂.applies true _ l,
    hi,outside n]

theorem Judgment.search_shift (ρ : F) :
    Search X D σ h α (units r₀ (x.link i),units r₀ (x.link j))
      false k x.live (touched (lo x j) (residue X x i j ρ) k) := by
  have e := j₀.search_direct
  refine ⟨e.frame,e.fst,e.snd,e.live,?_⟩
  intro p m
  rw [e.hit _ m]
  by_cases z : lo x j p = 0
  · simp [touched,residue,z]
  simp [touched,z]

end NR15.Root.Index
