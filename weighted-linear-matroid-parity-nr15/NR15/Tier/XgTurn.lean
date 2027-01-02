import NR15.Tier.XfTurn
import NR15.Root.MdGuided
import NR15.Flag.GlassBasis
import NR15.Flag.RailGrant
import NR15.Flag.RailRestore
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Spin.Deferred Branched Branched.Rescan.Period
open NR15 NR15.Root NR15.Watch NR15.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {κ κ' : Replace.Packet F} {i j t : Fin n} {b k o l d : ℕ}
  {z y : Cabinet F} {χ : Fin n → Bool} {p q π : Fin n → ℤ}
  {α : Spin.Structure (Fin n)} {γ : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f : Fin n → Fin n} {X : Set (Fin n)} {μ : Mem Bool}

open Phys.Bands

variable {T : ℕ} {δ r₀ : Fin n → ℕ}

open Spin.Deferred.Nested
variable {J K : Matrix (Fin n) (Fin n) F} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {root : Fin n → Fin n}

open Branched.Reduce Branched.Reduce.Peel Branched.Rescan NR53.Repair.Actual.Forest

open NR53.Repair.Actual.Middle.Veil.Release
variable {m : Menu n} {τ : Account n} {φ g : Fin n → Fin n}
  {X₀ H₀ L : Set (Fin n)} {Y : Set (Fin n)} {side : Fin n → Bool}

variable {ν : Fin n → Prop} {χ' : Fin n → Bool}

variable {x : Tableau F}

open NR15.Cedar
variable {P' : FamilyOut F (Fin n)} {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' : Fin n → ℤ} {I : Set ℕ}

open NR15.Radius NR53.Branched.Refill NR53.Branched.Rescan.Renew
open NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
variable {h W r₁ p₁ : ℕ} {Λ : Selection r₁} {a₀ : Layout p₁ Λ n} {V : Grid F}
  {C D : Matrix (Fin n) (Fin n) F} {labels mates : Mem ℕ} {inc : Mem ℤ}
  {b₀ : Review.Data F}


open Prefixes
variable {w : Review.Data F} {solver : Sparse.Input F → Sparse.Stage F}
  {β : Spin.Structure (Fin n)} {G D₀ D₁ : Matrix (Fin n) (Fin n) F}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {O : Form F (Fin n → F)}
  {out : Raise.Done F} {file : Refill.File F} {z' : Cabinet F}

open NR15.Filtered
namespace Pinnacle

open Spin.Deferred.Nested.Cut
variable {N H R R' t₀ b₁ P₀ : ℕ} {η : Replace.Packet F} {G₀ : Fin n → FamilyOut F (Fin n)}
    {pin : Fin n → Fin n}


open NR15.Root.Mid Branched.Restart Period.Bound
variable {x₁ : Pencil F} {y₁ : Atlas F} {S₀ S : Selection r₁} {s : S ⊆ S₀}
    {task : Reprice.Task (Ordinary.Name p₁ S₀) n} {c ξ ζ : Upper (Fin n)}
    {Q P₁ P₂ : FamilyOut F (Fin n)}
    {E E₁ E₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {A O₁ : Wedge.Form F (Fin n → F)} {σ : Fin n → ℤ}
    {z₀ : Shelf F} {U V₀ W₀ : Grid F} {D' : Postorder.Split.Table} {p₀ : Mem ℕ}
    {a : Mem ℕ} {h₁ : Mem F} {u₁ : Addr} {symbols : Mem Bool}

open Lobby Glass
variable {j₁ : Fin n → Fin n}

open Intake
variable {buf : Buffer F} {M' : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {p₂ : ℕ} {a₁ : Layout p₂ (∅ : Selection 0) n} {U₂ : Grid F}
    {q₁ : Fin n → ℤ}

open NR15.Reel NR15.Shoal NR15.Log Transit
open Postorder Postorder.Split

variable {m₁ : Mem Bool} {Q₁ Q₂ : ℕ} {strip : Splice.Strip F} {V₁ V₂ : Matrix (Fin n) (Fin n) F}


open NR15.Hull

def lengthAt (w : Review.Data F) (i : Fin n) (r : ℕ) :=
  ∑ k ∈ range r, if Hull.hit (previous w) (revised w n) i k then 1 else 0

set_option maxHeartbeats 1300000 in
theorem old_height (t : Review.Prepared w a₀ α J χ) :
    Hull.HeightBound w.file.tape w.runs.1 (revised w n) (6*w.cap) := by
  apply Hull.heightBound (X:=previous w)
  intro i
  let P := fun r => lengthAt w i r ≤ 6*w.cap ∧
    (i ∉ Review.earlier w n r → lengthAt w i r = 0)
  suffices P w.size from this.1
  apply t.combine
  · simp [P,lengthAt]
  intro m _ γ j b e f z
  let A := fun k => Hull.hit (previous w) (revised w n) i k
  have loc {k : ℕ} (a : k < w.blocks j) (h : A (j+k)) :
      i ∈ Set.range e ∧ w.blocks j ≤ 6*w.cap := by
    obtain ⟨⟨l,b₀,g⟩,h⟩ := h
    have v := f.slots.slice t.directory.indexed a
    obtain ⟨_,_,_,y,_⟩ := t.kept
    obtain ⟨_,_,r⟩ := f.root.tape y
    have u := r.taped.span.inside _ v.1 v.2
    have sz := f.limits.2
    have ht : (w.ids j).1.2 ≤ w.cap := le_of_not_gt fun x => g (f.unchanged x l (u l b₀))
    have c := f.active_rows
    exact ⟨f.full.size ▸ u i h,by omega⟩
  let y := ∑ k ∈ range (w.blocks j), if A (j+k) then 1 else 0
  have split : lengthAt w i (j+w.blocks j) = lengthAt w i j + y := by
    rw [lengthAt,sum_range_add];rfl
  have zero (x : i ∉ Set.range e) : y = 0 := by
    exact sum_eq_zero fun k a => ite_eq_right fun h => x (loc (mem_range.mp a) h).1
  dsimp only [P] at z ⊢
  rw [split,f.prefix_eq]
  refine ⟨?_,fun g => by rw [z.2 (fun h => g (.inl h)),zero (fun h => g (.inr h)),Nat.add_zero]⟩
  by_cases p : i ∈ Set.range e
  · rw [z.2 (fun u => Set.disjoint_left.mp f.disjoint_prefix u p),Nat.zero_add]
    unfold y
    by_cases g : w.blocks j ≤ 6*w.cap
    · rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
      exact (card_filter_le ..).trans (by rw [card_range];exact g)
    have k : y = 0 := sum_eq_zero fun _ a => ite_eq_right fun h =>
      g (loc (mem_range.mp a) h).2
    exact k.trans_le (Nat.zero_le _)
  rw [zero p,Nat.add_zero]
  exact z.1

end Pinnacle
end NR53.Repair.Actual.Middle.Veil
