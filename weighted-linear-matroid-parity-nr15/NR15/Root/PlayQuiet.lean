import NR15.Root.Speakers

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

theorem Judgment.speaker
    (b : Books) :
    (hears X x i j k y l r₀ b).1 =
      ((h,σ,quietMode (proto X x i j k y l),k),
        pair r₀ (x.link i) (x.link j) (proto X x i j k y l)) := by
  simp [hears,Index.speaker,ring,j₀.start.stock.height,j₀.start.stock.chart,splitAt,proto,scored]

theorem Judgment.quietPlay (m : DNS.Book.Good mark S)
    (s : Level X x i j k ρ) (e : Vanish (normal X) (residue X x i j ρ))
    (p : Chain X x.cols (lo x j) P₁) :
    ∃ b, LiveSet X x i j k y l r₀ mark b h σ ∧
      Plays X D σ h α (hears X x i j k y l r₀ b) (fun t => residue X x i j ρ t ≠ 0)
        (directOut P₁) x.live S ∧ DNS.Book.Good b.1 (shell P₁ ∪ S) := by
  obtain ⟨x₁,r,u⟩ := j₀.start.first m p
  have w := (j₀.quiet_iff s).mpr e
  refine ⟨(x₁,x₁),?_,⟨⟨_,_,_,j₀.search_quiet s,?_⟩,?_⟩,u⟩
  · unfold LiveSet supports
    simp only [w,Bool.true_or,ite_true]
    change (readBoth F).Runs (takeTwo r₀ (startShell mark) (linksOf r₀ (x.link j)) k) _ _
    rw [← j₀.lo_peak s.1]
    exact both_read r r
  · have e : subtractor (proto X x i j k y l) = ρ := s.2.symm
    rw [j₀.speaker,w,pair,ite_eq_left w,e]; rfl
  intro a d _
  have eq : select (hears X x i j k y l r₀ (x₁,x₁)) a = put x₁ a := by
    rw [select,j₀.speaker]
    simp [w,hears,Index.speaker,ring,voices]
  rw [eq,directOut]
  simpa [union_assoc,union_comm,union_left_comm] using put_ok u a

theorem Judgment.nonsilent (s : Level X x i j k ρ) (m : Present (normal X) (residue X x i j ρ)) :
    quietMode (proto X x i j k y l) = false := by
  obtain ⟨l,r,t⟩ := m
  exact Bool.eq_false_iff.mpr fun a => t ((j₀.quiet_iff s).mp a _ r)

end NR15.Root.Index
