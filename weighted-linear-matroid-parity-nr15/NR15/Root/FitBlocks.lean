import NR15.Root.Winning

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Loom
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {X D R V S T : Finset ℕ} {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {x y w : Sheet F} {J : Net.Plan} {L M H : Log F} {t : Tag F}
    {v : ℕ → I → F} {g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {C C' : Wires.Code F} {o : Wires.Gate F} {mem : Mem F}

variable {P P' : Cable} {s s' : Program F}

variable {line : ℕ → Bool × ℤ} {shade : I → Bool × ℤ} {tags : Mem (Tag F)}

variable {keep : Mem Bool} {e : Hint F} {logs : Mem (Index.Message F)}

variable {B : Pack F} {z₀ y₀ : Sheet F} {θ ψ : ℕ → F} {J₁ J₂ : Net.Plan}
  {k₀ : I} {v₀ : Index.Receipt}

open NR15.Flag.Ordered.TF (Primary emitted priorSpan)
variable {K : Matrix I I F} {f : I → F} {owner : I → I} {ρ : I → ℕ} {heavy : I → Prop}
    {P₁ Q₁ : Log F} {τ : Tip F}

open NR53.Skew

variable {history : Mem Index.Receipt} {A₀ : ℕ → Sheet F} {U₀ : ℕ → Log F}
    {order : Mem (ℕ × ℕ)} {r₀ : ℕ → ℕ}

variable {G₀ : Finset I} {e₀ : I → ℕ} {o₀ : Mem ℕ} {k₁ : I}
    {W : Sequence I F} {r₁ : Mem ℕ} {L₀ : Grid F}

variable {H₀ : Mem (Wires.Principal F)} {Z₀ : Wires.Flagged F}
    {q₀ : I → I → F} {z₁ : Wires.Formula F}

open DNS DNS.RangeCheck
variable {g₁ : DNS.Stack} {E₀ : Mem DNS.Stack}

variable {u₀ : Wires.Principal F} {q₁ : I → F}
open NR15.Flag.Ordered.TF (Priority)

variable {B₁ B₂ B₃ : Finset I} {P₀ : Net.Plan} {D₁ : Stages I F}
    {j₀ : I} {Y₀ : Sequence I F}
open Matrix Module

open NR15.DP
variable {A₁ : Columns F} {P₂ : Finset ℕ} {D₂ : ℕ → I → F}

variable {W₀ : Stages I F} {h₀ : Finset ℕ}
    {X₀ : List (Net.Token I F)} {Z₂ : Net.Deck I F}
    {u₂ : ℕ → ℕ}

inductive Kept (I F : Type) [Field F] [DecidableEq I] : Finset I → Stages I F → Prop where
  | endAt {U} : Kept I F U []
  | next {U T} {M : Block I F} {W} (aside : Disjoint U T)
      (p : ∀ u ∈ M, u.2 ⊆ T ∧ u.2.Nonempty) (g : Kept I F (U ∪ T) W) :
      Kept I F U (M :: W)

def volume (η : ℕ → Finset I) (R : Finset ℕ) :=
  ∑ i ∈ R, (1 + (η i).card)

def Compact (η : ℕ → Finset I) (R : Finset ℕ) :=
  volume η R ≤ 2 + 2*(Net.support η R).card

theorem compact_add (z : Compact η R) (m : i ∉ R)
    (d : Disjoint (Net.support η R) (η i)) (n : (η i).Nonempty) :
    Compact η (insert i R) := by
  have a : Net.support η (insert i R) = Net.support η R ∪ η i := by
    rw [Net.support,biUnion_insert,union_comm];rfl
  rw [Compact,a,card_union_of_disjoint d,volume,sum_insert m]
  have t := card_pos.mpr n
  unfold Compact volume at z
  omega

def Fit (Z : Net.Deck I F) (η : ℕ → Finset I) (U : Finset I) :=
  ∀ u ∈ Z, Compact η u.2 ∧ Net.support η u.2 ⊆ U

theorem fit_initial (a : η 0 = ∅) (b : η 1 = ∅) : Fit (Net.base I F) η ∅ := by
  intro u h
  obtain rfl := List.mem_singleton.mp h
  simp [Compact,Net.support,volume,a,b]

theorem fit_block (z : Fit Z₂ η B₁) (q : Net.StackOK V A₁ D₂ η R Z₂)
    (v : Net.Packet K V A₁ D₂ η R X₀)
    (d : Disjoint B₁ B₂)
    (p : ∀ u ∈ X₀.map Prod.fst, u.2 ⊆ B₂ ∧ u.2.Nonempty) :
    Fit (Net.batch K Z₂ X₀) η (B₁ ∪ B₂) := by
  intro w h
  rcases Net.mem_batch.mp h with e|⟨u,m,b,n,rfl⟩
  · exact ⟨(z _ e).1,(z _ e).2.trans subset_union_left⟩
  obtain ⟨s,t⟩ := z _ n
  obtain ⟨r,g⟩ := p _ (List.mem_map.mpr ⟨u,m,rfl⟩)
  rw [← v.value u m] at r g
  refine ⟨compact_add s (fun l => v.notMem m (q.bound _ n l)) (d.mono t r) g,?_⟩
  change Net.support η (insert u.2 b.2) ⊆ _
  rw [Net.support,biUnion_insert,union_comm]
  exact union_subset_union t r

end NR15.Root.Loom
