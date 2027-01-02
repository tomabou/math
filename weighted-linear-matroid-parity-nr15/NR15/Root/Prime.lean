import NR15.Root.Halls
import NR15.Root.WaveJoin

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

variable {stack : Stack} {cmd : Op}

variable {c₀ c₁ c₂ : Core F} {b₀' b₁ b₂ : ℕ}

variable {a₁ a₂ m m₁ m₂ d₀ d₁ d₂ b₃ : ℕ} {book₀ book₁ : DNS.Book} {u₃ : Plot F}

variable {mask : Mem Bool} {v₀ : ℕ}

open NR15.Root.Flag
variable {J J₁ J₂ : Net.Plan}

variable {a₀' a₁' a₂' : Archive F} {history : Mem Receipt} {order : Mem (ℕ × ℕ)}

variable {τ : Schema}

variable {s : Intervals}
variable (t₄ : Layout X D h α σ)
include t₄

theorem Layout.prime (q : Room N X D Z u h α f c) (a : site y = f.2.1)
    (v₀ : ink y = true → ∀ i, width σ ≤ i → table y i = 0) :
    ∃ β g b, Includes α β ∧ (Index.install F).Runs (σ,f,y) g (depth σ (ink y)+1) ∧
      Room N X D Z u h β g b ∧ (∀ τ, Private X D β τ y) ∧
      b ≤ c + (if ink y then 2*width σ else 0) := by
  by_cases e : ink y = true
  · have v : ∀ d, origin (active σ (table y) X) (active σ (table y) D) d =
        active σ (table y) (origin X D d) := by intro d; cases d <;> rfl
    have s : 0 + width σ < 2^h := by simpa using t₄.height
    have r := q.print (k:=0) (n:=width σ) (F:=F) (test:=has) (p:=by circuit) (σ,table y)
      (show active σ (table y) X ⊆ X from filter_subset ..)
      (show active σ (table y) D ⊆ D from filter_subset ..)
    have w (d : Bool) : (∀ i ∈ active σ (table y) (origin X D d),
        0 ≤ i ∧ i < 0 + width σ) ∧
        (∀ i, 0 ≤ i → i < 0 + width σ → (has ((d,(σ,table y)),i) = true ↔
          i ∈ active σ (table y) (origin X D d))) ∧
          0 ∉ active σ (table y) (origin X D d) := by
      refine ⟨fun i m => ⟨Nat.zero_le _,by simpa using (mem_filter.mp m).2.1⟩,?_,
        fun z => t₄.no _ (mem_filter.mp z).1⟩
      intro i _ l
      have l' : i < width σ := by simpa using l
      simp [active,has,t₄.row _ _ l',l']
    obtain ⟨g,p,z⟩ := r (by intro d; rw [v]; exact w d) s
    rw [depth,ite_eq_left e]
    refine ⟨_,g,_,Includes.more ..,Job.branch_true e ⟨_,⟨rfl,Nat.succ_pos _⟩,p⟩,z,?_,?_⟩
    · intro τ _
      rw [a,q.2.size]
      refine ⟨Nat.lt_succ_self _,?_⟩
      intro d i l
      by_cases m : i < width σ
      · cases d <;> simp [sites,origin,World.expand,active,m]
      cases d <;> simp [sites,origin,World.expand,active,m,v₀ e i (not_lt.mp m)]
    have b (S : Finset ℕ) : (active σ (table y) S).card ≤ width σ :=
      (card_le_card (show active σ (table y) S ⊆ range (width σ) from
        fun _ m => mem_range.mpr (mem_filter.mp m).2.1)).trans_eq (card_range _)
    rw [ite_eq_left e]
    have bx := b X
    have := b D
    omega
  exact ⟨α,f,c,.refl _,Job.branch_false (Bool.eq_false_iff.mpr e) ⟨rfl,Nat.succ_pos _⟩,
    q,fun _ z => False.elim (e z),Nat.le_add_right ..⟩


end NR15.Root.Index
