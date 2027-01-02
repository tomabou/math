import NR15.Root.TendQueue

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Tend
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

open Hall Cargo
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {S T X Q D U : Finset I}
    {h k d : I → I} {χ : I → Bool} {ρ : I → ℕ} {x y z : I} {i j n : ℕ}
    {R V H P J : Finset ℕ} {e e' : ℕ → Role I F} {t : Bool → I}


variable {f a : I → F}

open Display Carrier
variable {Z A A₁ W : Finset I} {Y : ℕ → Finset I} {v : ℕ → I → F}
    {D₀ : Port.Factors F} {r : ℕ → ℕ} {o : I → ℕ} {L : Mem Bool} {f₀ f₁ : Mem ℕ}
    {c₀ c₁ : Cargo.Canvas F} {s s₁ s₂ : Stack} {m l p q p₁ q₁ X₀ r₀ N : ℕ}
    {E : Gate.Board} {b b' : Cards F} {ε : ℝ} {δ : 0 < ε}
    {ℒ : Grid F} {z₀ : Carrier.Notes F} {desk : Cargo.Desk F}
    {permit : ℕ → Finset I → Prop} {J₁ : Job F (TF.Request F) (Loom.Package F)}

variable {u v : Role I F}

theorem same (p : u.Valid B k ρ) (q : v.Valid B k ρ)
    (g : u.region = v.region) (z : Unseen u.zone u.control f) :
    Unseen v.zone v.control f := by
  cases u with
  | source => exact False.elim p
  | first =>
    cases v with
    | source => exact False.elim q
    | second => contradiction
    | first =>
      simp only [Role.region,Section.first.injEq] at g
      obtain ⟨rfl,rfl,rfl⟩ := g
      exact z
  | second S l x =>
    cases v with
    | source => exact False.elim q
    | first => contradiction
    | second T m y =>
      simp only [Role.region,Section.second.injEq] at g
      obtain ⟨rfl,rfl⟩ := g
      have a₀ : axis F x ⬝ᵥ f = 0 := z.2
      rw [axis_dot] at a₀
      have b₀ : On {l} f := by
        intro i t
        by_cases b : i = x
        · exact b.symm ▸ a₀
        exact z.1 i (by simp [Role.zone,b,mem_singleton.mpr.mt t])
      exact ⟨b₀.mono (singleton_subset_iff.mpr (mem_insert_self ..)),by
        change axis F y ⬝ᵥ f = 0
        rw [axis_dot];exact b₀ y (mem_singleton.mp.mt q.2.2)⟩

structure Remaining (B : Matrix I I F) (k : I → I) (A W U : Finset I)
    (V : Finset ℕ) (e : ℕ → Role I F) (D : Finset ℕ) (Y : ℕ → Finset I) : Prop where
  yard : Yard B k (A ∪ pending D Y)
  space : A ∪ pending D Y ⊆ W
  free : Disjoint (A ∪ pending D Y) U
  part : ∀ i ∈ D, AllOrNone k (Y i)
  off : ∀ i ∈ D, Disjoint A (Y i)
  separate : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → Disjoint (Y i) (Y j)
  absent : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → ∀ l ∈ Y i, ∀ r ∈ Y j, B l r = 0
  hidden : ∀ i ∈ V, ∀ x, Unseen (domain e i) (weight e i) x →
    ∀ l ∈ pending D Y, (B *ᵥ x) l = 0

end NR15.Root.Tend
