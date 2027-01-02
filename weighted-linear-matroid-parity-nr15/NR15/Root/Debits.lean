import NR15.Root.Active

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

def fees (x : Sheet F) :=
  ∑ l ∈ x.named, if (x.expression l).2.2 = 0 then 0 else x.black l

theorem fees_draft (g : Good X x) (a : Col F) (t : Tag F) :
    fees (x.draft a t) = fees x + x.charged t := by
  let y := x.draft a t
  let unit := fun z : Sheet F => fun i => if (z.expression i).2.2 = 0 then 0 else z.black i
  have e := g.1.draft_ext a t
  have w : (∑ i ∈ x.named, unit y i) = ∑ i ∈ x.named, unit x i := by
    apply sum_congr rfl
    intro i m
    simp only [unit,y,e.black m,e.tagged _ m]
  have z : unit y x.free = x.charged t := by simp [y,unit,charged,black,draft]
  change (∑ i ∈ insert x.free x.named, unit y i) =
    (∑ i ∈ x.named, unit x i) + x.charged t
  rw [sum_insert g.1.new,z,w,add_comm]

structure Debits (h : ℕ) (σ : Schema) (x x₁ : Sheet F) (L : Log F)
    (c c' m d : ℕ) : Prop where
  turns : d + 3 * x₁.lead.card + 2 ≤ 3 * x.lead.card
  pay : m + charge h c' + 16*rate h σ + 40*rate h σ*x₁.lead.card + full h σ*fees x ≤
    charge h c + 40*rate h σ*x.lead.card + 4*rate h σ*L.length +
      full h σ*(fees x₁ + x₁.lights L)

def Sleep (X D : Finset ℕ) (σ : Schema) (h n : ℕ) : Property F :=
  fun x i j x' L => ∀ {α r c}, Active n X D σ h x α r c →
    Ready X D σ x i → Ready X D σ x j → x'.free ≤ n →
    ∀ {stack : Stack} {mark : DNS.Book} {S a b}, Orders i j a b →
      ValidStack stack → DNS.Book.Good mark S →
      ∃ β r' c' m d, Includes α β ∧
        Travel F (launch r stack a b mark) (r',stack) m d ∧
        Active n X D σ h x' β r' c' ∧ More r.2.2 r'.2.2 (raises S L) ∧
        Debits h σ x x' L c c' m d

theorem sleep_flip (s : Sleep X D σ h n x i j x₁ L) :
    Sleep X D σ h n x j i x₁ L := by
  intro α r c p q o v stack mark S a b l
  exact s p o q v l.flip

theorem lead_fee (h n : ℕ) (σ : Schema) : h+1 ≤ rate h σ :=
  Nat.le_mul_of_pos_right _ (by omega)

end NR15.Root.Index
