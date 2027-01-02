import NR15.Root.HallRemain

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hall
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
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

/-- A selected arm receives a fresh socket. Its old star contributes
exactly the strictly higher surviving arms. Other stars are unchanged. -/
structure Morph (K B : Matrix I I F) (h k : I → I) (ρ : I → ℕ) (d : I → I)
    (S X T : Finset I) : Prop where
  before : Yard K h S
  after : Yard B k T
  ranks : Ranked k ρ
  inside : X ⊆ S
  choice : Path.Choice h id X
  out : ∀ i ∈ T, i ≠ k i → i ∈ S ∧ i ≠ h i
  still : ∀ i ∈ S, h i ∉ X → i ∈ T ∧ k i = h i
  fork : ∀ j ∈ X, j ≠ h j → Socket K (d j) j ∧ d j ∉ S
  later : ∀ j ∈ X, j ≠ h j → ∀ i ∈ S, h i = h j → i ≠ h i →
    (i ∈ T ∧ i ≠ k i ↔ ρ j < ρ i) ∧ (ρ j < ρ i → k i = d j)

def carry (k : I → I) (T Q : Finset I) :=
  ((T ∩ Q).filter (fun i => i ≠ k i)).biUnion (fun i => {k i,i})

theorem mem_carry : l ∈ carry k₀ T Q ↔
    ∃ i ∈ T, i ∈ Q ∧ i ≠ k₀ i ∧ (l = k₀ i ∨ l = i) := by
  simp only [carry,mem_biUnion,mem_filter,mem_inter,mem_insert,mem_singleton]
  exact exists_congr fun i => by tauto

theorem fresh_arm (a : ∀ i, h (h i) = h i) (x : Path.Choice h id X) (m : i₀ ∈ X) :
    h i₀ ∈ X ∧ ∃ l ∈ X, l ≠ h l ∧ h l = h i₀ := by
  obtain ⟨j,u,n,d⟩ := x _ m
  exact ⟨(d _ (a _)).mpr (.inl rfl),j,(d _ u).mpr (.inr rfl),by rw [u]; exact n,u⟩

theorem one_arm (x : Path.Choice h id X)
    (u : i₀ ∈ X) (m : i₀ ≠ h i₀) (v : j₀ ∈ X) (n : j₀ ≠ h j₀) (e : h i₀ = h j₀) :
    i₀ = j₀ := by
  obtain ⟨k,_,_,q⟩ := x _ v
  exact (((q _ e).mp u).resolve_left (fun r => m (r.trans e.symm))).trans
    (((q _ rfl).mp v).resolve_left n).symm

end NR15.Root.Hall
