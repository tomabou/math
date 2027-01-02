import NR15.Root.TestFacts

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


namespace Symbol
open NR15.DP Finset
variable {V R X Y P Q U₀ N : Finset ℕ}
    {A B : Columns F} {a b c d : Col F} {i j k n : ℕ} {r : F}


variable {L M : Log F} {t : Tag F} {e : Hint F} {S₀ : Option (Finset ℕ)}

variable {Z Z' Z₀ : Finset ℕ} {p : ℕ → Prop} {out : ℕ → Finset ℕ}

variable {H₀ : Log F} {D₀ W : Finset ℕ} {l : ℕ}

namespace Sheet
variable {x y z x₀ x₁ x₂ : Sheet F}

variable {D : Finset ℕ}

variable {J : Net.Plan} {η : ℕ → Finset I}

variable {v₀ : ℕ → I → F} {g₀ : I → F}

variable {a₀ b₀ : ℕ} {θ : ℕ → F}

def Blank (x : Sheet F) (k : ℕ) := ∀ i ∈ x.named, x.cols i k = 0
def Dormant (k : ℕ) (x : Sheet F) :=
  Blank x k ∧ k ∈ x.live

def Sleep (x : Sheet F) (_ _ : ℕ) (y : Sheet F) (L : Log F) :=
  ∀ k, Dormant k x → Dormant k y ∧ ∀ t ∈ L, t.1.1 ≠ k ∧ t.1.2.1 ≠ k

theorem sweep_asleep (q : Sweep F p out Z Z' L) (m : k ∈ Z) (t : ¬ p k) :
    k ∈ Z' ∧ ∀ e ∈ L, e.1.1 ≠ k ∧ e.1.2.1 ≠ k := by
  induction q with
  | stop => simp [m]
  | @fire _ _ i _ _ v _ _ ih =>
    have h : i ≠ k := fun r => t (r ▸ v)
    obtain ⟨u,w⟩ := ih (mem_erase.mpr ⟨h.symm,m⟩)
    refine ⟨u,?_⟩
    intro e d
    rcases List.mem_cons.mp d with rfl|n
    · exact ⟨h,h⟩
    exact w _ n

def Separate (k : ℕ) (L : Log F) := ∀ e ∈ L, e.1.1 ≠ k ∧ e.1.2.1 ≠ k

theorem Separate.raise (q : Separate k L) (P : Finset ℕ) : Separate k (raises P L) := by
  intro e m
  obtain ⟨v,h,rfl⟩ := List.mem_map.mp m
  exact q v h
theorem Separate.add (q : Separate k L) (v : Separate k M) : Separate k (L++M) :=
  fun _ t => (List.mem_append.mp t).elim (q _) (v _)

variable (h₀ : Appeal X x i j P Q) (d₀ : Dormant l x)
include h₀ d₀

theorem Appeal.quiet :
    hi X x i j l = 0 ∧ lo x j l = 0 ∧ residue X x i j r l = 0 := by
  simp [hi,lo,trim,DP.skip,residue,d₀.1 _ h₀.late,d₀.1 _ h₀.early]

theorem Appeal.dormant_loan (w : l ∈ Z) : Dormant l (x.loan i j k r Z) := by
  refine ⟨?_,w⟩
  intro i₀ m
  rcases mem_insert.mp m with rfl|b
  · simp [loan,draft,shrink,clip,d₀.1 _ h₀.late,d₀.1 _ h₀.early]
  have p : i₀ ≠ x.free := (h₀.good.1.early _ b).ne
  simp [loan,draft,shrink,p,d₀.1 _ b]

end Sheet
end Symbol
end NR15.Root.Flag
