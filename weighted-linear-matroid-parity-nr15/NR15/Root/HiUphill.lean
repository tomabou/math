import NR15.Root.HiArrival
import NR15.Regrade.Start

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

open NR15.Shoal NR53.Branched.Rescan.Renew
variable {Y₀ : Atlas F} {c₁ : Fin p → ℤ} {old newer : Mem Bool} {labels : Mem ℕ}
  {P₁ : Mouth.Scale} {k₀ t₁ : ℕ} {s₁ : Raise.Batch F}
  {solver : Sparse.Input F → Sparse.Stage F} {b₁ : Bank.New F n}
  {ζ : Target F (Ordinary.Name p S) n}

theorem FrameOn.reprice (h : FrameOn d₁ z₀ C)
    (a : Corrected ζ (currentPin n z₀) (evalAt n z₀.1.1.1.2) (piles n z₀) C D Y₀) :
    FrameOn d₁ Y₀.1 (transport D C) := by
  obtain ⟨_,u,_⟩ := a.table
  constructor
  · intro i j v
    obtain ⟨_,_,_,_,_,A,_,p,g⟩ := u.listed
    rw [p] at v
    exact h.same _ _ (g _ _ ((home_iff A _ _).mp v))
  intro i j l w
  by_cases b : currentPin n z₀ i = currentPin n z₀ j
  · rw [h.same _ _ b]
    exact u.safe _ _ b l w
  exact h.move a.localD a.prices b w

theorem uphill (h : FrameOn d₁ z₀ C)
    (a : Regrade.Result τ A c₁ L l v d old newer labels z₀ x C P₁ k₀ t₁ s₁ solver ν' G b₁)
    (e : ν'.place = τ.place) :
    ∃ M, Roots (Recording.label τ) (currentPin n b₁.state) (shade n b₁.state)
       (evalAt n b₁.state.1.1.1.2) (piles n b₁.state) (transport b₁.change C) M ∧
      readable n (Regrade.restored s₁ solver b₁) = Uncut.change (transport b₁.change C) M ∧
      FrameOn d₁ b₁.state (transport b₁.change C) := by
  obtain ⟨V,r⟩ := a.good.holds
  obtain ⟨M,u,y⟩ := r.table
  have m : Recording.label ν' = Recording.label τ := by
    funext i
    simp only [Recording.label,Reprice.Task.name,Reprice.Task.snd,e]
  refine ⟨M,?_,y.symm,h.reprice r⟩
  rw [← m]
  exact roots_of_level u

end Logbook
end NR15.Root.High
