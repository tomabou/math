import NR15.Root.HiBridge
import NR15.Root.HiEmit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Logbook
open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Phys.Reader.Collect NR53.Branched
open NR53.Branched.Refill NR53.Branched.Restart NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open NR53.Wedge.Spin NR15.Vote
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {t : Replace.Packet F} {π s q : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}
  {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
  {c : Mem F} {e : Fin m ↪ Fin n}
  {y : Refill.File F} {pack : Package F}

open NR53.Wedge.Spin.Fold
variable {f g : Replace.Packet F} {θ : Bool}

open NR15.Cedar
variable {o₀ : ℕ} {X : Tableau F} {I : Set ℕ}

open NR15.Laurel
variable {R : Request F} {ν : Reprice.Task (Ordinary.Name p S) m}

local notation "depthZ" => Prod.snd (Prod.fst (Prod.fst (Prod.fst (Prod.fst z))))
local notation "identity" => Function.Embedding.refl (Fin n)

open NR53.Phase
variable {B : Matrix (Fin n) (Fin n) F}

variable [NeZero n]

open NR53.Skew NR53.Skew.Hubs Matrix
open NR53.Repair.Actual.Middle NR53.Repair.Actual.Forest
variable {D C G : Matrix (Fin n) (Fin n) F} {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {K₀ : Grid F} {root : Fin n → Fin n}

variable {H : Form F (Fin n → F)} {b₀ : ℕ}
  {β γ : Spin.Structure (Fin n)} {μ : Fin n → Fin n} {Q P : Fin n → ℤ}
  {z₀ : Cabinet F} {d₁ : Gap (Fin n)}
  {ν' : Reprice.Task (Ordinary.Name p S) n}
open NR53.Repair


def IdentityAt (τ : Reprice.Task (Ordinary.Name p S) n) (R : Request F) :=
  Locates R.1 (layout τ) τ.place.toEmbedding

theorem identity_at (q : Branched.Filed τ B π z)
    (h : Names (layout τ) v) (m : Masks u J S) (y : ArchiveOut F) :
    IdentityAt τ (request r p z v u y) :=
  ⟨q.length,rfl,rfl,h,m.one,fun _ _ => rfl,fun _ => rfl,fun _ => q.head _⟩

theorem IdentityAt.sort (u : IdentityAt τ R)
    (z₀ : d ≤ n) (h' : ∀ i : Fin n, R.2.1.1.2.1 i.val = true ↔ i.val < d) :
    SortedAt n d R := by
  obtain ⟨e,h,m⟩ := Locates.inside u R.2.1.1.2.1
  have j : Function.Surjective e := by
    intro i
    have q : i ∈ Set.range e := by rw [m];exact τ.place.surjective i
    exact q
  have a : ∀ k, ∀ e : Fin k ↪ Fin n, Assign (copy R).1.1 e (leafBits n R.2.1) →
      Function.Surjective e → SortedAt n d R := by
    intro k e h j
    have t : k = n := by simpa using Fintype.card_congr (Equiv.ofBijective e ⟨e.injective,j⟩)
    subst k
    have y := self (order_sort (r:=R.1.size) (w:=R.1.includeAt) h h')
    subst e
    exact ⟨h.size,count_rows h.bound z₀ (fun i => (h.row i).trans (h' i)),h⟩
  exact a _ e h j

variable {c₁ : Postorder.Split.Table}

theorem IdentityAt.names (u : IdentityAt τ R) (e : SortedAt n d R)
    (p₀ : Follows μ (Recording.label τ)) :
    FixedTags μ τ (refolded (copy R) c₁) := by
  rw [refolded_eq]
  have h : ∀ i, identity (τ.place i) = τ.place.toEmbedding i := fun _ => rfl
  exact ⟨Locates.heads u e.align h,Locates.names u e.align h,p₀⟩

theorem spread (b : Bridge τ μ P C x R.2.2 α Q D)
    (e : SortedAt n d R) :
    Bridge τ μ P C x (refolded (copy R) c₁).1.tape α Q D := by
  rw [refolded_eq]
  exact b.spread e.align.slots rfl

theorem appeal (u : IdentityAt τ R) (e : SortedAt n d R) :
    ∀ i : ↥S, (refolded (copy R) c₁).2.1.2.2 i.val.val = ((layout τ).unit i).val := by
  rw [refolded_eq]
  have h : ∀ i, identity (τ.place i) = τ.place.toEmbedding i := fun _ => rfl
  exact (Locates.names u e.align h).one

end Logbook
end NR15.Root.High
