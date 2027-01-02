import NR15.Root.HiUphill
import NR15.Root.HiScenery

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

theorem board_unique (a : Roots (Recording.label τ) (currentPin n z₀) (shade n z₀)
     P (piles n z₀) C M)
    (b : Roots (Recording.label ν') (currentPin n z₀) (shade n z₀)
     Q (piles n z₀) D N) (e : Uncut.change C M = Uncut.change D N) :
    C = D := by
  have g : M = N := by
    apply LinearMap.ext
    intro x
    rw [← Phys.columns x,map_sum,map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_smul,map_smul]
    exact congrArg (fun v => x i • v)
      ((Twig.together (a.view.here i) (b.view.here i)).1 i rfl)
  rw [← g] at e
  exact change_injective e a.inject

set_option maxHeartbeats 660000 in
theorem prepared (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (j₀ : Branched.Filed τ B π z) (h : Local L S z)
    (a : Regrade.Frame τ A c₁ L l v d old newer labels (Branched.start z 0) x C M) :
    ∃ d₁ : Gap (Fin n), FrameOn d₁ (Branched.start z 0) C ∧ Covers d₁ L S v.2.2 := by
  obtain ⟨g,k,w⟩ := (local_rewrite (show Window.axes z = n from j₀.length)).mp h
  obtain ⟨_,_,_,G,N,_,_,b,u⟩ := scenery a₀ j₀.length k
  obtain ⟨_,_,q⟩ := a.ready
  have e : G = C := board_unique b.roots q.roots (b.board.symm.trans q.physical)
  refine ⟨g,e ▸ u,?_⟩
  intro i y j z' c f d m
  exact w i y j z' c f ((j₀.addr _).trans ((q.holds.names.one ⟨i,y⟩).symm.trans d))
    ((j₀.addr _).trans ((q.holds.names.one ⟨j,z'⟩).symm.trans m))

end Logbook
end NR15.Root.High
