import NR15.Root.HiSlip
import NR15.Root.HiCensus
import NR15.Root.HiGraft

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

variable {c₁ : Postorder.Split.Table} {bit : Mem Bool} {Y : Grid F}

open NR53.Phys.Bands NR15.Ridge

theorem Outline.job (D : Postorder.Job F) : Outline n D.1 D.refreshed := by
  refine ⟨rfl,?_,?_⟩
  · intro k h
    ext i
    change (D.newFlags k).2.2.2.2 i.val = true ↔ (D.flags k).2.2.2.2 i.val = true
    change k < D.count at h
    simp only [Postorder.Job.newFlags,Postorder.Job.actions,tab_in _ _ h]
  intro k h
  change (D.newFlags k).2.2.2.1 = (D.flags k).2.2.2.1
  change k < D.count at h
  simp only [Postorder.Job.newFlags,Postorder.Job.actions,tab_in _ _ h]

theorem SortedAt.trace (e : SortedAt n d R) :
    Outline n R.2.2 (refolded (copy R) c₁).1.tape := by
  rw [refolded_eq]
  exact ⟨rfl,fun _ h => Set.ext (e.align.slots.zone _ h),e.align.slots.time⟩

def MeasuredBy (n : ℕ) (x y : Cabinet F) :=
    ∀ (φ : Set (Fin n) → ℕ) (i : Fin n),
      Meter.value φ (Ridge.deck n y) i ≤ Meter.value φ (Ridge.deck n x) i

theorem weigh_out (o : Catalog n z₀ f) (p : Level.Sound n z₀)
    (q : Reduce.Peel.Trace n f g) (j : Outline n g pack.1.tape)
    (a : Branched.Full A w L J S l (convert pack) d₀)
    (b : anchored (convert pack).1) (s₀ : pack.1.width = n)
    (k₀ : Rebuilt A w L J S l pack) :
    MeasuredBy n z₀ (Branched.start (convert pack).1 0) := by
  obtain ⟨m,_,_,_,_,_,_,r⟩ := k₀
  have e := r.size.symm.trans s₀
  subst m
  have so := (Canopy.Sorted.trim o.marked.sorted q).same j.len (fun _ g => (j.area _ g).symm)
  have h : Catalog n (Branched.start (convert pack).1 0) pack.1.tape :=
    ⟨(Cedar.legal r.order.kept r.count).valid so,fun i => (Cedar.played (x:=pack.1) s₀ i).symm⟩
  have u := sound a b s₀
  intro φ i
  rw [← o.mass p,← h.mass u,j.mass]
  exact decline q

end Logbook
end NR15.Root.High
