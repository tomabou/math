import FastLDMI.Amber.Height

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Amber
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {path : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Stash
open Small Motion Stability Tower
open scoped Classical
variable {G : Finset V} {d : Decision V K} {α : ℤ} {μ : V → V}
variable {g : Grove.Code.Result V K} {o' : Event V K} {ζ : Option (Event V K)}
variable {W : Type} [Fintype W] [DecidableEq W] {Y : Matrix W V K}

open Crest Pulse
variable {v : Axis V}  {Z : Matrix V W K} {ρ : List (Event V K)}
open Rise
variable {T : MM.Seed} {R β c y₀ u₀ v₀ : ℕ} {J : Finset V}
    {Z₀ : Matrix V W K} {fast : Bool}

variable {e₀ : Current.Entry V K} {l₀ l₁ l₂ : List (Current.Entry V K)} {x₀ : Store V K}
    {U : Type} [DecidableEq U] [Fintype U] {e : U → V} {Y₀ Y₁ : Matrix V V K}
    {g₀ : V → K} {f' : V → K}
variable {S : V → Answer V K} {Y₂ : V → Matrix V V K} {F : V → Store V K}


open Atlas
variable {X₀ X₁ X₂ X₃ : Ink V K} {H : Matrix V V K} {I : Finset V}
    {x₁ x₂ x₃ : Store V K}

variable {H₁ H₂ H₃ : Matrix V V K} {p₀ : V} {r : List (Event V K)} 
open Brook

variable {Z₂ Y₃ Z₃ : V → Matrix V V K} {F₁ : V → Store V K}


open Harbor
variable {p : ℕ} {is : List V} {u₁ u₂ : ℕ}


variable {kern : MM.Kernels} {z₀ : Answer V K} {d₀ : ℕ}



open Glen
variable {root : V} {tail : List (Event V K)} {top₀ : Event V K} {a₀ : Option V}

variable {a₁ a₂ : ℤ}


theorem released_eq (M : ℕ) (D C : Finset V) (h : V) (q : V → ℤ) (l : ℤ)
    (f : V → K) (x : Store V K) :
    (released M D C h q l f x:ℤ) = Balance.cutCost M D C (Rise.crown h q l f x) x := by
  unfold released
  apply Int.toNat_of_nonneg
  unfold Balance.cutCost
  exact sub_nonneg.mpr (Int.ofNat_le.mpr (sum_le_sum fun i _ => Balance.stacks_le ..))

theorem loss (b : I ⊆ C) (M : ℕ) (D : Finset V) (h : V) (q : V → ℤ)
    (l : ℤ) (f : V → K) (x : Store V K) :
    (∑ i ∈ I, coin M D C (Rise.crown h q l f x) i) ≤
      (∑ i ∈ I, coin M D C x i) + released M D C h q l f x := by
  let y := Rise.crown h q l f x
  let r := fun i => (coin M D C y i:ℤ) - (coin M D C x i:ℤ)
  have a : (∑ i ∈ I,r i) ≤ ∑ i ∈ C,r i :=
    sum_le_sum_of_subset_of_nonneg b fun i _ _ =>
      sub_nonneg.mpr (Int.ofNat_le.mpr (Balance.stacks_le ..))
  simp only [r,sum_sub_distrib,← Nat.cast_sum] at a
  change (∑ i ∈ I, coin M D C y i) ≤ _
  rw [← Int.ofNat_le,Nat.cast_add,released_eq,Balance.cutCost,reserve,reserve]
  unfold y at *
  omega

def Paid (M : ℕ) (D C : Finset V) (x : Store V K) (r : List (Event V K)) (I : Finset V)
    (t : ℕ) :=
  ∃ F : V → List (Stash.Trace V),
    (∀ i ∈ I, stack C x i = r.map snap ++ F i) ∧
    (∑ i ∈ I, coin M D C x i) ≤ (∑ i ∈ I, debt D M (F i)) + t

theorem Paid.empty (x : Store V K) (M : ℕ) (D C : Finset V) : Paid M D C x [] C 0 :=
  ⟨stack C x,fun _ _ => rfl,sum_le_sum fun i _ => debt_tail _⟩

theorem Paid.prefix (a : Paid M D C x r I t) (b : I ⊆ C)
    (h : V) (q : V → ℤ) (l : ℤ) (f : V → K) :
    Paid M D C (Rise.crown h q l f x) (stamp C h l f x.toBed :: r) I
      (released M D C h q l f x + t) := by
  obtain ⟨F,u,v⟩ := a
  refine ⟨F,?_,(loss b M D h q l f x).trans (by omega)⟩
  intro i g
  rw [Balance.stacked,u i g]
  rfl

theorem Paid.keep (a : Paid M D J y r I t) (b : I ⊆ J) (z : Keep J C y x) :
    Paid M D C x r I t := by
  obtain ⟨F,u,v⟩ := a
  refine ⟨F,fun i g => (z.stack (b g)).symm.trans (u i g),?_⟩
  apply le_trans (le_of_eq _) v
  refine sum_congr rfl fun i g => ?_
  rw [coin,coin,z.stack (b g)]


end
end FastLDMI.Amber
