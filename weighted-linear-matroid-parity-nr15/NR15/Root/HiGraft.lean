import NR15.Root.HiCrossing
import NR15.Root.HiRider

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

structure Delivered (τ : Reprice.Task (Ordinary.Name p S) n)
    (d : ℕ) (a : Gap (Fin n)) (z : Depot F) : Prop where
  size : z.1.1.1.1.1 = n
  rows : z.1.1.1.1.2 = d
  localizes : Respects a (Branched.start z 0)
  unit : ∀ i : ↥S, z.1.2 i.val.val = ((layout τ).unit i).val

theorem Delivered.place (s₁ : Delivered τ d d₁ z) (l : Covers d₁ L S v.2.2)
    (h : Names (layout τ) v) : Local L S z := by
  rw [local_rewrite (show Window.axes z = n from s₁.size)]
  refine ⟨d₁,s₁.localizes,?_⟩
  intro i b j y a c w t
  exact l i b j y a c ((h.one _).trans ((s₁.unit ⟨i,b⟩).symm.trans w))
    ((h.one _).trans ((s₁.unit ⟨j,y⟩).symm.trans t))

local notation "mk" => refolded (copy R) c₁

theorem SortedAt.rates (e : SortedAt n d R) :
    (Refill.File.width (Prod.fst mk)) = n ∧ (Refill.File.rows (Prod.fst mk)) = d ∧
    readable n (Refill.File.table (Prod.fst mk)) = cut (mk).2.2 (readable n R.2.1) ∧
    ∀ i : Fin n, (mk).2.2 i.val = 0 → (Refill.File.table (Prod.fst mk)).2 i.val = R.2.1.2 i.val := by
  rw [refolded_eq]
  exact ⟨e.size,e.high,e.raw,e.charge⟩

set_option maxHeartbeats 1500000 in
theorem graft (u : IdentityAt τ R) (e : SortedAt n d R)
    (s₀ : Before τ z₀ x C P M) (h : Holds A w L J S (layout τ) d v l x)
    (a : FrameOn d₁ z₀ C) (o : ∀ i : Fin n, bit i.val ≠ true)
    {l' : Ordinary.Answer} (u₀ : Rebuilt A w L J S l' mk)
    (b : R.2.1.1 = (prior n z₀ x).1.1)
    (p : ∀ i : Fin n, R.2.1.2 i.val = (prior n z₀ x).1.2 i.val)
    (t : R.2.2 = (voidJob n (prior n z₀ x).2 (prior n z₀ x).1 bit Y).refreshed) :
    Delivered τ d d₁ (convert mk).1 := by
  obtain ⟨α,Q,D,j⟩ := emit (Y:=Y) s₀ h o
  rw [← t] at j
  have z₁ := spread (c₁:=c₁) j e
  obtain ⟨m,ν,_,_,_,_,_,r⟩ := u₀
  obtain ⟨m₀,w₀,t₀,k⟩ := e.rates (c₁:=c₁)
  have g := r.size.symm.trans m₀
  subst m
  refine ⟨m₀,w₀,crossing z₁ a (u.names e s₀.roots.group) r
    (fun i w => (k i w).trans (p i)) ?_,appeal (c₁:=c₁) u e⟩
  rw [t₀,readable,readable,b]

end Logbook
end NR15.Root.High
