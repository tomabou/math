import NR15.Root.PlayQuiet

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

variable {P₁ P₂ : Finset ℕ} {b₁ : Books}

variable (j₀ : Judgment X D σ h α x r₀ i j P Q k y l)
include j₀

def valAt (r : Stock F) (i j : ℕ) (w : ToneData F) (p : ℕ) :=
  if straight w then get (chart r) (units r j) p
    else deltaVal (units r i) (units r j) (subtractor w) (chart r) p

theorem Judgment.loudPlay
    (s : Search X D σ h α (units r₀ (x.link i),units r₀ (x.link j)) false k x.live pred)
    (n : quietMode (proto X x i j k y l) = false)
    (w : ∀ p ∈ D, valAt r₀ (x.link i) (x.link j) (proto X x i j k y l) p = b₀ p)
    (d : DNS.Book.Good b₁.1 (shell P₁ ∪ S))
    (e : DNS.Book.Good b₁.2 (shell (insert k P₂) ∪ S)) :
    Plays X D σ h α (hears X x i j k y l r₀ b₁)
      pred (alternative b₀ k P₁ P₂) x.live S := by
  refine ⟨⟨_,_,_,s,?_⟩,?_⟩
  · rw [j₀.speaker,n,pair,ite_eq_right (by simp [n])]
  intro p m _
  have r : select (hears X x i j k y l r₀ b₁) p =
      put (if b₀ p = 0 then b₁.1 else b₁.2) p := by
    rw [← w _ (j₀.start.below m)]
    change put (if quietMode (proto X x i j k y l) ||
      decide (valAt r₀ (x.link i) (x.link j) (proto X x i j k y l) p = 0) then b₁.1 else b₁.2) p = _
    simp only [n,Bool.false_or,decide_eq_true_eq]
  rw [r,Flag.Symbol.alternative]
  split
  · simpa only [insert_union] using put_ok d p
  simpa only [insert_union] using put_ok e p

theorem Judgment.directPlay (m : DNS.Book.Good mark S)
    (s : Loud X x.cols (hi X x i j) (lo x j) k x.live Z L)
    (p : Chain X x.cols (lo x j) P₁) (q : Chain X x.cols (x.cols k) P₂) :
    ∃ b, LiveSet X x i j k y l r₀ mark b h σ ∧
      Plays X D σ h α (hears X x i j k y l r₀ b)
        (touched (hi X x i j) (lo x j) k) (alternative (lo x j) k P₁ P₂) x.live S := by
  obtain ⟨a,r,u⟩ := j₀.start.first m p
  obtain ⟨b,t,z⟩ := j₀.start.second m j₀.start.high_short s.aim.top (s.aim.touched s.present) q
  obtain ⟨e,n,_⟩ := j₀.still (j₀.straight_rule s).2
  refine ⟨(a,b),?_,j₀.loudPlay j₀.search_direct n ?_ u z⟩
  · rw [LiveSet,supports,e,Bool.or_true,ite_eq_left rfl]
    exact both_read r t
  intro p d
  rw [valAt,ite_eq_left e,j₀.start.stock.chart]
  exact j₀.start.image₂.applies true _ d

theorem Judgment.loanPlay (m : DNS.Book.Good mark S)
    (s : Loud X x.cols (lo x j) (residue X x i j ρ) k x.live Z L)
    (p : Chain X x.cols (residue X x i j ρ) P₁) (q : Chain X x.cols (x.cols k) P₂) :
    ∃ b, LiveSet X x i j k y l r₀ mark b h σ ∧
      Plays X D σ h α (hears X x i j k y l r₀ b)
        (touched (lo x j) (residue X x i j ρ) k)
        (alternative (residue X x i j ρ) k P₁ P₂) x.live S := by
  have o := (j₀.loan s).2
  have v := j₀.start.right.2
  obtain ⟨a,r,u⟩ := j₀.start.chain m (j₀.start.left.2.residue v ρ).normal (j₀.head o) p
  obtain ⟨b,t,z⟩ := j₀.start.second m v.normal s.aim.top (s.aim.touched s.present) q
  have e := j₀.active o
  have n := j₀.nonsilent o s.present
  refine ⟨(a,b),?_,j₀.loudPlay (j₀.search_shift ρ) n ?_ u z⟩
  · simp only [LiveSet,supports,e,n,Bool.or_false,Bool.false_eq_true,ite_false]
    exact both_read r t
  intro p d
  have d' : subtractor (proto X x i j k y l) = ρ := o.2.symm
  have w : p ∉ cell X x.link (x.link j) :=
    fun e => disjoint_left.mp j₀.start.disj (mem_cell.mp e).1 d
  rw [valAt,ite_eq_right (by simp [e]),d',deltaVal,j₀.start.stock.chart,
    j₀.start.image₁.applies true _ d,j₀.start.image₂.applies true _ d]
  simp [residue,hi,outside w]

end NR15.Root.Index
