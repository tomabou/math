import NR15.Root.HiReceived
import NR15.Root.HiTwigs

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


def armID (v : Addr) (k : ℕ) (b : Bool) : ℕ :=
  if b then v.2.1 (v.1 k) else v.1 k

def realID (n p : ℕ) (v : Addr) : Set (Fin n) :=
  {i | ∃ k < p, ∃ b : Bool, armID v k b = i.val}

theorem signal_id (h : Names a v) (k : Fin p) (b : Bool) :
    armID v k.val b = (a.leg (k,b)).val := by
  cases b
  · exact h.tip _
  exact h.other _

theorem real_id (h : Names a v) :
    realID n p v = Set.range a.leg := by
  ext i
  constructor
  · rintro ⟨k,t,b,r⟩
    exact ⟨(⟨k,t⟩,b),Fin.ext ((signal_id h ⟨k,t⟩ b).symm.trans r)⟩
  rintro ⟨⟨j,b⟩,rfl⟩
  exact ⟨j.val,j.isLt,b,signal_id h j b⟩

theorem initial_price (d₁ : Source A w L J S l u z x v τ B s α)
    (c₀ : Masks u J S) (e₀ : Tight A w L J S J S)
    (e : (office r p z v l u x).2.2 i.val = 0)
    (p₁ : ∀ k < (initialArchive z).1, i ∈ Old.area n (initialArchive z) k →
      ¬ Tiny (Old.area n (initialArchive z) k)) :
    (office r p z v l u x).1.table.2 i.val = x.2 i.val := by
  rw [(office_eq d₁.filed.length).2.1,ready]
  rw [office_pass d₁.filed.length] at e
  rw [d₁.align.charge i e]
  refine ((unchanged d₁.reduce.1 c₀ e₀).2 i).trans ?_
  rw [Restart.normalized,d₁.filed.length]
  rcases d₁.arc with b|b <;> exact price b p₁

theorem identity_entry (h : G i = axis F i) (k : G j = axis F j) (c₀ : c i.val = 0)
    (c₁ : c j.val = 0) : cut c (Repair.transport G B) i j = B i j := by
  rw [cut,Matrix.of_apply,ite_eq_left ⟨c₀,c₁⟩,Repair.transport,mul_apply]
  simp only [Matrix.transpose_apply,show ∀ m, G j m = axis F j m from congrFun k]
  change _ ⬝ᵥ axis F j = _
  rw [dot_axis,mul_apply]
  change G i ⬝ᵥ _ = _
  rw [h,axis_dot]

end Logbook
end NR15.Root.High
