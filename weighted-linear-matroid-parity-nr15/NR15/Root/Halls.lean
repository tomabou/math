import NR15.Root.Stripes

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

variable (s₀ : Stripes X D σ s h)
include s₀

theorem Stripes.add (p : Room N X D Z u h α f c) (a : i < count σ) :
    ∃ f' : Vault,
      (addStripe F).Runs (((σ,s),i),f) f' ((s i).2+1) ∧
      Room N X D Z u h (α.expand (stripe σ X i) (stripe σ D i)) f'
        (c + (stripe σ X i).card + (stripe σ D i).card) := by
  have t := s₀.bound i a
  have y (d) : origin (stripe σ X i) (stripe σ D i) d = stripe σ (origin X D d) i := by
    cases d <;> rfl
  obtain ⟨f',w,r⟩ := p.print (test:=striped) (F:=F) (p:=by circuit)
    (k:=(s i).1) (n:=(s i).2) (σ,i)
    (show stripe σ X i ⊆ X from filter_subset ..)
    (show stripe σ D i ⊆ D from filter_subset ..)
    (by
      intro d
      rw [y]
      refine ⟨s₀.reach i a d,fun j l r => ?_,fun e => s₀.no d (mem_filter.mp e).1⟩
      have b := r.trans_le t
      simp [stripe,striped,s₀.row d j b,b]) (t.trans_lt s₀.size)
  exact ⟨f',⟨_,⟨rfl,Nat.succ_pos _⟩,w⟩,r⟩

theorem Stripes.span_le (p : i < count σ) (d : Bool) :
    (stripe σ (origin X D d) i).card ≤ (s i).2 := by
  have v : stripe σ (origin X D d) i ⊆ Ico (s i).1 ((s i).1+(s i).2) :=
    fun j z => mem_Ico.mpr (s₀.reach i p d j z)
  simpa using card_le_card v

def billRows (s : Intervals) (k : ℕ) := ∑ i ∈ range k, ((s i).2+1)

theorem Stripes.build (m : k ≤ count σ) (b : Room N X D Z u h emptyWorld f 0) :
    ∃ α r c, Job.Trace (addStripe F) (σ,s) f k r (1 + billRows s k) ∧
      Room N X D Z u h α r c ∧ c ≤ 2 * billRows s k ∧ α.size = k ∧
      ∀ i < k, ∀ d, sites α d i = stripe σ (origin X D d) i := by
  induction k with
  | zero => exact ⟨_,_,_,by simp [billRows];exact .nil,b,Nat.zero_le _,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨α,f',c,t,r,w,y,g⟩ := ih (by omega)
    obtain ⟨q,l,b⟩ := s₀.add (F:=F) r m
    rw [show billRows s (k+1) = billRows s k + ((s k).2+1) by
      simp only [billRows,sum_range_succ],← add_assoc]
    refine ⟨_,_,_,t.push l,b,?_,congrArg Nat.succ y,?_⟩
    · have x : (stripe σ X k).card ≤ (s k).2 := s₀.span_le m false
      have d : (stripe σ D k).card ≤ (s k).2 := s₀.span_le m true
      omega
    intro i h d
    by_cases v : i = k
    · subst i
      cases d <;> simp [sites,origin,World.expand,y]
    have l : i < k := by omega
    rw [← (Includes.more ..).sites (by omega : i < α.size)]
    exact g i l d

end NR15.Root.Index
