import NR15.Root.ShiftRun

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

structure Tasked (X D : Finset ℕ) (σ : Schema) (h n : ℕ)
    (x : Sheet F) (i j : ℕ) (x₁ : Sheet F) (L : Log F) : Prop
    extends Charged X D x i j x₁ L where
  recurse : i ∈ x.named → j ∈ x.named → x.link i ≠ x.link j →
    Sleep X D σ h n x i j x₁ L

theorem tasked (g : Good X x)
    (m : i ∈ x.named ∪ D) (v : j ∈ x.named ∪ D) :
    ∃ y L, Tasked X D σ h n x i j y L := by
  by_cases b : i ∈ x.named ∧ j ∈ x.named ∧ x.link i ≠ x.link j
  · obtain ⟨a,d,e⟩ := b
    have t := ((savings X (F:=F)).and (Sheet.sleep X)).and (sleep X D σ h n)
    obtain ⟨_,_,p,⟨u,s⟩,v⟩ := t.both (t.run (ceiling X)) g a d e
      (before_limit _ _ _ _) (before_limit _ _ _ _)
    exact ⟨_,_,⟨⟨.call a d e p u.1,fun k _ _ => s k⟩,fun _ _ _ => u.2⟩,
      fun _ _ _ => v⟩
  obtain ⟨_,_,t⟩ := advanced g m v
  exact ⟨_,_,⟨t,fun a d e => False.elim (b ⟨a,d,e⟩)⟩,
    fun a d e => False.elim (b ⟨a,d,e⟩)⟩

def allowance (h : ℕ) (σ : Schema) (x : Sheet F) (c : ℕ) :=
  charge h c + 44 * rate h σ * x.potential + full h σ * (2 * ∑ i ∈ x.lead, x.black i)

theorem settled (g : Feed X D x i j x₁ L) (a : Debits h σ x x₁ L c b₁ m d₁) :
    m + allowance h σ x₁ b₁ ≤ allowance h σ x c := by
  have p := Nat.mul_le_mul_left (4*rate h σ) g.budget
  have q := Nat.mul_le_mul_left (full h σ) g.paid
  have r := Nat.mul_le_mul_left (40*rate h σ)
    (card_le_card g.ext.live)
  change full h σ * (2 * (∑ i ∈ x₁.lead, x₁.black i) + fees x₁ + x₁.lights L)
    ≤ full h σ * (2 * (∑ i ∈ x.lead, x.black i) + fees x) at q
  unfold allowance Sheet.potential
  unfold Sheet.potential at p
  linarith [a.pay]

def Warm (X D : Finset ℕ) (σ : Schema) (x : Sheet F) (i : ℕ) :=
  i ∈ x.named → Ready X D σ x i

structure Shown (D : Finset ℕ) (x : Sheet F) (mask : Mem Bool) : Prop where
  dark : ∀ i ∈ D, mask i = true
  clear : ∀ i ∈ x.named, mask i = false
  done : ∀ i ∈ D, i < x.free
  quiet : ∀ i, x.free ≤ i → mask i = false

theorem Shown.after (u : Shown D x mask) (z : Grows X x x₁) :
    Shown D x₁ mask := by
  refine ⟨u.dark,fun i m => ?_,fun i m => (u.done _ m).trans_le z.ext.later,fun i m => u.quiet _ (z.ext.later.trans m)⟩
  rcases (z.count i).mp m with a|a
  · exact u.clear _ a
  exact u.quiet _ a.1

end NR15.Root.Index
