import NR15.Root.HiRoute
import NR15.Root.HiTwin
import NR53.TieLabMidClockMeasure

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

theorem change_injective (e : Uncut.change C M = Uncut.change D M)
    (u : Function.Injective M) : C = D := by
  have r := LinearMap.surjective_of_injective u
  ext i j
  obtain ⟨x,p⟩ := r (axis F i)
  obtain ⟨y,q⟩ := r (axis F j)
  have g := congrArg (fun B => x ⬝ᵥ B *ᵥ y) e
  rw [Uncut.apply_change,Uncut.apply_change,p,q,axis_dot,axis_dot] at g
  exact (dot_axis (C i) j).symm.trans (g.trans (dot_axis _ _))

theorem view_change (h : Phys.Uncut B root (piles n (Branched.start z 0))
    (currentPin n (Branched.start z 0)) (entries n (Branched.start z 0)) C M)
    (j : ∃ y, View D (Recording.label τ) (piles n (Branched.start z 0))
      (currentPin n (Branched.start z 0)) (entries n (Branched.start z 0)) y)
    (w : Roots (Recording.label τ) (currentPin n (Branched.start z 0))
       (Repair.shade n (Branched.start z 0)) (evalAt n (Branched.start z 0).1.1.1.2)
       (piles n (Branched.start z 0)) G N) (e : D = Uncut.change G N) :
    C = G := by
  obtain ⟨y,j⟩ := j
  have a : M = N := by
    apply LinearMap.ext
    intro x
    rw [← Phys.columns x,map_sum,map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_smul,map_smul]
    exact congrArg (fun v => x i • v)
      ((Twig.together (h.chart.here i) (w.view.here i)).1 i rfl)
  have c : B = Uncut.change C M := Matrix.ext h.all
  exact change_injective (c.symm.trans ((Twig.single h.chart j).2.trans
    (e.trans (by rw [a])))) h.inject

structure Illustration (n : ℕ) [NeZero n] (z : Depot F) (x : Tableau F) (K : Grid F)
    (C : Matrix (Fin n) (Fin n) F) : Prop where
  grid : Phys.Uncut.Depicts z.1.1.1.1.2 C (fun i => z.1.1.1.2.2.2 i.val) K
  orig : readable n x = Phys.Uncut.change C (Old.basis n (initialArchive z) (initialArchive z).1)
  clean : let t := Restart.normalized z x
          readable n t.1 = Phys.Uncut.change C (Old.basis n t.2 t.2.1)

end Logbook
end NR15.Root.High
