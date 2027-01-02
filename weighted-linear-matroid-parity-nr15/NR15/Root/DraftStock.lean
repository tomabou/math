import NR15.Root.DropMinor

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

def add (r : Stock F) (y : Device F) (i : ℕ) (t : Tag F) : Stock F :=
  (r.1,(free r + 1,r.2.1.2),store (units r) (free r) y,store (linksOf r) (free r) i,
    store (tagsOf r) (free r) t)

theorem free_top (g : Good X x) (m : i ∈ x.named) : ceiling X ≤ x.free := by
  have f := g.1.early _ m
  suffices X.sup id ≤ x.free-1 by unfold ceiling; omega
  exact Finset.sup_le fun i t => Nat.le_sub_one_of_lt (g.1.early _ (g.1.via t))

variable (p₀ : Stocked X D σ h α x r₀)
include p₀

theorem Stocked.draft (g : Good X x) (layout : Layout X D h α σ) (m : t.1 ∈ x.named)
    (q : Image X D α σ a₀ y) (p : Parent X a₀ i) (r : ink y = x.ink t.1) :
    Stocked X D σ h α (x.draft a₀ t) (add r₀ y i t) := by
  have s := g.1.draft_ext a₀ t
  have v := free_top g m
  have old : ∀ j ∈ x.named, j ≠ x.free := fun _ d => (g.1.early _ d).ne
  have z : ∀ j ∈ X, (x.draft a₀ t).cols j = x.cols j :=
    fun _ d => s.values _ (g.1.via d)
  have z' : (x.draft a₀ t).cols x.free = a₀ := by simp [Sheet.draft]
  refine ⟨p₀.profile,congrArg (· + 1) p₀.free,?_,g.1.via.trans s.sub,?_,?_,?_,?_,?_⟩
  · intro b
    rw [minor_draft g v]
    exact p₀.minor b
  · intro j d l
    rcases mem_insert.mp d with rfl|u
    · rw [z']
      exact fun e _ k n => (q.members (δ:=e) layout k n).trans_le q.cut
    rw [s.values _ u]
    exact p₀.first _ u l
  · intro j d
    change ink (store (units r₀) (Index.free r₀) y j) = _
    rw [p₀.free]
    rcases mem_insert.mp d with rfl|u
    · simp [Sheet.draft,r]
    rw [store_other _ _ (old _ u),s.mono _ u]
    exact p₀.color _ u
  · intro j d
    change store (tagsOf r₀) (Index.free r₀) t j = _
    rw [p₀.free]
    rcases mem_insert.mp d with rfl|u
    · simp [Sheet.draft]
    rw [store_other _ _ (old _ u),s.tagged _ u]
    exact p₀.tags _ u
  · intro j d
    simp only [add,units,linksOf,p₀.free]
    rcases mem_insert.mp d with rfl|u
    · rw [z',store_same,store_same]
      exact fun _ => ⟨q,p⟩
    rw [s.values _ u,store_other _ _ (old _ u),store_other _ _ (old _ u)]
    exact p₀.data _ u
  obtain ⟨v,w⟩ := p₀.grades
  refine ⟨v,w.cap,fun i l k j d => ?_⟩
  rw [z _ l]; exact w.dag _ l k _ d

end NR15.Root.Index
