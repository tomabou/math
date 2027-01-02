import NR15.Root.LedgerServe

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

variable {k₀ d₀ : I → I} {S₀ T₀ U₀ X₀ Y₀ : Finset I}


open Hall Vault
variable {id : I → ℕ} {α₀ : Mem ℕ} {s q : Stack} {z₀ : Vault.Product F}
    {d₁ : Mem F} {φ : Fin s.1 ≃ ↥Q} {n n₀ n₁ : ℕ}
variable {u₁ : Sheet F} {D₂ : ℕ → Finset I} {f₁ : ℕ → I → F}

open Hubs

def inspect (a : Grid F) (j : ℕ) (u : Stack) :=
  Stack.spread u (fun _ => 0) (fun i => a i (j+1))

theorem quick_inspect : Quick F (fun x : Grid F × ℕ × Stack => x.2.2.1)
    (fun x => inspect x.1 x.2.1 x.2.2) :=
  Stack.pay_spread (show Fixed F (fun x : (Grid F × ℕ × Stack) × ℕ =>
    x.1.1 x.2 (x.1.2.1+1)) by circuit)
    (by circuit) (by circuit) (Quick.unit _) (fun _ => by simp)

def Solved (id : I → ℕ) (K : Matrix I I F) (S : Finset I)
    (P V : Finset ℕ) (v : ℕ → I → F) (a : Grid F) :=
  ∀ j ∈ P ∩ V, ∃ b : F, b ≠ 0 ∧ ∀ i ∈ S, a (id i) (j+1) = (b • (K *ᵥ v j)) i

variable {χ : I → Bool} {a₁ : Grid F} {v₁ : Spine.Seed F}

theorem Solved.cast (d : Solved id K S P V v a₁) (g : Graded K χ Bool.not)
    (y : Prepared B k₀ X id χ v₁) (u : X ⊆ S) (l : Pointed id X s)
    (p : j ∈ P ∩ V) (m : MonoRow χ α (trim (chosen e j) (weight e j)))
    (r : Bay.Rays K P V (chosen e) (weight e) v) :
    let z := M1.process (v₁,inspect a₁ j s)
    (Partition.job M1.pay_process).Runs (v₁,inspect a₁ j s) z
      (2*(X.card+1)*((dark χ X).card+1)) ∧
      ∃ L U, Reached B k₀ X (K *ᵥ v j) X L U ∧ Stack.Lists z.2 (U.image id) := by
  obtain ⟨b,h,c⟩ := d _ p
  obtain ⟨d,y₁⟩ := tone_signal g (r _ p) m b
  have e : ∀ i ∈ X, inspect a₁ j s (id i) = (b • (K *ᵥ v j)) i := by
    intro i q
    have m : id i ∈ support s := by rw [l.2.1]; exact mem_image_of_mem _ q
    rw [inspect,Stack.spread_on m,c _ (u q)]
  obtain ⟨p,L,U,t,k⟩ := y.one y₁ e
  exact ⟨p,L,U,shrink_signal h t,k⟩

end NR15.Root.Ledger
