import NR53.PivotMeaning
import NR53.PivotLayout
import NR53.PivotTransfer

/-! The prices read down the real stack paths and at the remaining free endpoints are the signed prices of the current completed basis. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
section
open Finset Matrix Skew Skew.Hubs Wedge Front
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {d : Mem ℕ} {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {z : Depot F} {live : Mem Bool} {b : Mem ℕ}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
open scoped symmDiff
variable {V Y : Selection p} {Z : Selection r} {x : Fin n}

structure Source (A : Mat F r p) (w : Fin p → ℤ) (J : Selection p) (S : Selection r)
    (τ : Reprice.Task (Ordinary.Name p S) n) (C : Matrix (Fin n) (Fin n) F)
    (s : Fin n → ℤ) (z : Depot F) : Prop where
  base : BaseForm A J S (layout τ) C
  signed : ∀ i, τ.toll (.inl i) = pairFee J w i
  filed : Filed τ C s z

namespace Source
variable (l : Source A w J S τ C s z)
include l

theorem rates (y : Ready A w J S L z) :
    Rates (layout τ) J w L (leafPrice n (start z 0)) := by
  obtain ⟨N,_,_,_,_,_,_,_,_,_,_,a⟩ := y
  have e : N = n := a.length.symm.trans l.filed.length
  subst N
  constructor
  · intro i
    have m : Sum.inl i ∈ realPairs p S :=
      mem_image_of_mem (Sum.inl : Fin p → Ordinary.Name p S) (mem_univ i)
    exact (l.filed.trace.fee _ m).trans (l.signed i)
  · intro j
    let i := τ.fst (.inr j)
    have b : (piles n (start z 0) i).1 = 0 := a.flat i
      ⟨_,a.pins.marked j,Or.inr (l.filed.named a j).1.symm⟩
    have t := l.filed.trace.depth i
    change originalPrice i _ (z.1.1.2 i.val) (piles n (start z 0) i) = _
    rw [original_base t (t.head.mp b)]
    exact (congrArg (fun u : Fin n => z.1.1.2 u.val) (l.filed.named a j).1.symm).trans
      (a.value j)

end Source

end

/-! All future physical support tests after the numerical step are represented by a unique signed pivot of the original tableau. -/
section
open Forest Skew Wedge Matrix
open Finset Phase Locations Graph
variable {F : Type} [Field F] [DecidableEq F] {m p n : ℕ} {A : Mat F m p}
  {t : TreeData} {G : Locations m t.1 (count t+1)}
  {S : Selection m} {J K : Selection p} {w : Mem Bool} {a : Mem ℤ}
variable {M : ℕ} {f : Fin (count t+1) → ℕ} {key : Depot F}
variable (b : ForSet m t S G) (v : ∀ i : Fin m, w i.val = true ↔ i ∈ S)

include b v
local notation "X" => request m p a t w
local notation "D" => readTree m t
local notation "W" => fun i : Fin p => a (Fin.val i)
local notation "Y" => planTo X M

local notation "Z" => ((X,key) : Job F)
variable (u : Ready A (fun i => a i.val) J S (readTree m t) key)
  (h : Feasible A (fun i => a i.val) (readTree m t) J S)
  (lim : G.Maxima A (fun i => a i.val) (readTree m t) J S f)
include u h lim

open scoped symmDiff

variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ} {T : Selection m}
local notation "E" => readTree m (tree Z)

theorem recorded (q : Source A W J S τ C s key) :
    Source A W J S τ C s (send Z).2.1 :=
  ⟨q.base,q.signed,through b v u h lim q.filed⟩

end

end NR53.Branched
