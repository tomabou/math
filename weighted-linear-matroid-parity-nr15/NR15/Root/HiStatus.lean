import NR15.Root.HiMix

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

variable {mp : Courier.Mix F} {xs : List (Slip F (Fin n))} {μ : Fin n → Fin n}


theorem property (a : Layout p S n) (i : Fin n) :
    (a.peer i ∈ Set.range a.leg ↔ i ∈ Set.range a.leg) := by
  by_cases h : i ∈ Set.range a.leg
  · refine iff_of_true ?_ h
    obtain ⟨⟨j,b⟩,rfl⟩ := h
    rw [Layout.peer_leg]
    exact ⟨_,rfl⟩
  rw [Layout.peer_other h]

theorem side (tw : Twin a (shades n x)) (e : ∀ i : Fin n, x.1.2.1 i.val = true ↔ i.val < d)
    (i : Fin n) : (a.peer i).val < d ↔ i.val < d := by
  have u := Layout.same_side (side:=fun k => x.1.2.1 k.val) tw i
  rw [← e,← e,u]

theorem confined_pair (p₁ : Peels a x g mp G) (tw : Twin a (shades n x))
    (e : ∀ i : Fin n, x.1.2.1 i.val = true ↔ i.val < d) :
    Repair.Internal (fun i => (i ∈ Set.range a.leg, i.val < d)) G := by
  intro i j b
  by_cases h : i = j
  · rw [h]
  by_cases m : a.peer i = j
  · subst j
    dsimp only
    rw [propext (property a i),propext (side tw e i)]
  exact (b (by simp [p₁.valid,binary,Gauge.byPair,axis,Ne.symm h,Ne.symm m])).elim

theorem applied (x : Fin n → F) (i : Fin n) :
    (binary a mp *ᵥ x) i =
      (mp i.val).2.1 * x i + (mp i.val).2.2 * x (a.peer i) := by
  have h : binary a mp i =
      (mp i.val).2.1 • axis F i + (mp i.val).2.2 • axis F (a.peer i) := rfl
  rw [mulVec,h,add_dotProduct,smul_dotProduct,smul_dotProduct,axis_dot,axis_dot]
  rfl

theorem Peels.status (p₁ : Peels a x g mp G) (tw : Twin a (shades n x))
    (e : ∀ i : Fin n, x.1.2.1 i.val = true ↔ i.val < d)
    (m : ∀ i ∈ Set.range a.leg, c i.val = 0) :
    Courier.Status G c (Set.range a.leg) d mp := by
  refine ⟨p₁.unit,?_,?_⟩
  · intro i h j b
    have a₀ := internal_inverse (confined_pair p₁ tw e) i j b
    obtain ⟨v,t⟩ := Prod.mk.inj a₀
    exact ⟨m j (v ▸ h),iff_of_eq t.symm⟩
  intro i y u h
  rw [p₁.valid,applied,h i id]
  rcases p₁.good i with t|t
  · simp [t]
  rw [t,h (a.peer i) (side tw e _).mpr]

end Logbook
end NR15.Root.High
