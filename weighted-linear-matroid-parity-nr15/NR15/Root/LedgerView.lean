import NR15.Root.LedgerSum

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Ledger
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Hall
variable {I F : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {P V R : Finset ℕ} {A C : Columns F} {a b c d : Col F}
    {v : ℕ → I → F} {Y : ℕ → Finset I} {t : Bool → I}
    {S T U Q X Z : Finset I} {i j k : ℕ} {l m r : I} {α β : Bool}
    {x y z g f : I → F} {h : I → I} {ρ : I → ℕ}
    {L M N : Flag.Sequence I F} {u : Flag.Note I F}

variable {o : Role I F} {e : ℕ → Role I F}
open Role

variable {E J D H : Finset ℕ}

variable {k₀ d₀ : I → I} {i₀ j₀ p₀ q₀ : I} {S₀ T₀ U₀ X₀ Y₀ : Finset I}


open Hall Vault
variable {id : I → ℕ} {α₀ : Mem ℕ} {s q : Stack} {z₀ : Vault.Product F}
    {d₁ : Mem F} {φ : Fin s.1 ≃ ↥Q} {n n₀ n₁ : ℕ}
variable {u₁ : Sheet F} {D₂ : ℕ → Finset I} {f₁ : ℕ → I → F}

variable {φ₁ : Fin s.1 ≃ ↥(mass e t P)}
variable (w : Shows id P (chosen e) (mass e t P) (weight e) u₁)
    (r₁ : Represents id K S (mass e t P) s φ₁ z₀)
include w r₁

theorem Shows.project (p : j ∈ P) (m : out e i ∈ S) :
    sumAt s u₁ (z₀.2.1 (id (out e i))) (j+1) = echo K e t P i j := by
  rw [w.read p r₁.toOrdered (r₁.factor _ m),echo,shiftAt,dotProduct_neg,neg_neg,cast_dot,
    dotProduct_comm]

theorem Shows.key_at (p : j ∈ P) (a : Fin s.1) :
    sumAt s u₁ (z₀.1 a) (j+1) =
      key K (mass e t P) (Bay.stamp P (chosen e) (weight e) ⟨j,p⟩) (φ₁ a) := by
  rw [w.read p r₁.toOrdered (r₁.inv a)]
  rw [key,Schur.extend,dite_eq_left (φ₁ a).property]
  rfl

omit w in
theorem Represents.at_right (d : Shows id P (chosen e) (mass e t P) f₁ u₁)
    (p : j ∈ P) (u : l ∈ S) (g : On (chosen e j) (f₁ j)) (a : Alt K) :
    sumAt s u₁ (fun i => -z₀.2.2 i (id l)) (j+1) = (K *ᵥ f₁ j) l := by
  have y : trim (chosen e j) (f₁ j) = f₁ j := by
    ext i; by_cases b : i ∈ chosen e j
    · exact trim_in b _
    rw [trim_on _ _ _ b,g _ b]
  have h : On (mass e t P) (f₁ j) := g.mono (Bay.sub_whole p)
  rw [d.read p r₁.toOrdered (b:=Schur.cut (mass e t P) (K l)),y]
  · exact (dot_cut h (K l)).symm
  intro i
  rw [r₁.row _ u i,a.entry,neg_neg]; rfl

omit w r₁ in
def panel (s : Stack) (u : Sheet F) (z : Vault.Product F) :=
  tab (fun _ => 0) s.1 (fun i => sumAt s u (z.1 i))

theorem Shows.panel_at (p : j ∈ P) (a : Fin s.1) :
    panel s u₁ z₀ a (j+1) =
      key K (mass e t P) (Bay.stamp P (chosen e) (weight e) ⟨j,p⟩) (φ₁ a) := by
  rw [panel,tab_in _ _ a.isLt,w.key_at r₁ p a]

end NR15.Root.Ledger
