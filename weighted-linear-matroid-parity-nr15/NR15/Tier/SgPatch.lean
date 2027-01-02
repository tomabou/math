import NR15.Tier.SfCross
import NR53.InitLabPeriodLeafOrigin

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil

open Matrix Finset Skew Skew.Hubs Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Phys.Reader.Collect.ByOwner Branched Branched.Refill
open Ordinary Phase NR53.Repair.Actual.Forest
open Postorder Postorder.Split Contacts.Remap Observed
open Substitute.Pool Phys.Uncut Phys.Uncut.Timeline.Track
open NR15 NR15.Radius
variable {F : Type} [Field F] [DecidableEq F] {r p h n m l o j d W : ℕ}
  {T : Selection r} {book : Layout p T n}
  {C K G D : Matrix (Fin n) (Fin n) F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)} {g : Fin n → Fin n}
  {z : Cabinet F} {x y : Tableau F} {κ κ' : Replace.Packet F}
  {O : Form F (Fin n → F)}
  {α β γ : Spin.Structure (Fin n)} {π P Q : Fin n → ℤ}
  {side : Fin n → Bool} {Y : FamilyOut F (Fin n)}
  {A A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {heads labels : Mem ℕ} {i k : Fin n}
variable [NeZero n] {w : Review.Data F} {solver : Sparse.Input F → Sparse.Stage F}
  {issuer : Issuer F} {op : Sparse.Diagonal F}

open NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
open NR15.Reel NR15.Log NR15.Shoal
open NR53.Phys.Reader.Collect.Balance

variable {ι : Type*} {δ : ℝ} {u : ι → Review.Data F}
  {a₀ b₀ h₀ n₀ t₀ k₀ W₀ : ι → ℕ}
  {T₀ : ι → ℝ}

variable {root f : Fin n → Fin n} {σ π₀ : Fin n → ℤ} {X : Set (Fin n)}
  {mates : Mem ℕ} {b c : Bool}

variable {a : Fin n → Fin n} {p₀ : Fin n → ℤ} {L : Set (Fin n)}
  {u : Fin n → Fin n → F} {h₁ : Fin n → Pile F} {μ : Mem Bool}

variable {J : Matrix (Fin n) (Fin n) F} {fees inc : Mem ℤ}

variable {file : Refill.File F} {pin : Fin n → Fin n}
  {G₀ : Fin n → FamilyOut F (Fin n)} {R : ℕ} {Z : Grid F} {out : Rescan.Renew.Raise.Done F}

variable {J₀ : Matrix (Fin n) (Fin n) F}
open Branched.Rescan.Renew

variable {D₀ D₁ : Matrix (Fin n) (Fin n) F} {Y₀ Y₁ : FamilyOut F (Fin n)} {W' : (Fin n → F) →ₗ[F] (Fin n → F)}


open Branched.Rescan.Period
variable {z' : Cabinet F}


def patch (n : ℕ) (z : Cabinet F) (μ : Mem Bool) (y : Cabinet F) : Cabinet F :=
  let tip := tab 0 n fun i => if μ i then y.1.1.1.1.2.1 i else z.1.1.1.1.2.1 i
  let fees := tab 0 n fun i => if μ i then y.1.1.1.2 i else z.1.1.1.2 i
  let h := tab (blankPile F) n fun i => if μ i then y.2 i else z.2 i
  (((((z.1.1.1.1.1,tip,(fun _ _ => 0),fun _ => 0),fees),0,0,fun _ => 0),y.1.2),h)

structure Patched (n : ℕ) (X : Set (Fin n)) (z : Cabinet F) (file : Refill.File F)
    (P : Fin n → ℤ) (pin : Fin n → Fin n) (z' : Cabinet F) : Prop where
  size : (Repair.printed z').1 = (Repair.printed z).1
  active : ∀ i ∈ X, (Repair.printed z').2.1 i.val = (pin i).val ∧
    evalAt n z'.1.1.1.2 i = P i ∧ piles n z' i = file.pile n file.count i
  other : ∀ i ∉ X, (Repair.printed z').2.1 i.val = (currentPin n z i).val ∧
    evalAt n z'.1.1.1.2 i = evalAt n z.1.1.1.2 i ∧ piles n z' i = piles n z i

theorem LocalFolio.active_entry (p : LocalFolio file β X root π P B J pin G₀)
    (d : i ∈ X) :
    file.heads i.val = (pin i).val ∧ file.fees i.val = P i ∧
      file.towers i.val = file.pile n file.count i := by
  have u := i.isLt.trans_eq p.size.symm
  have t : file.line i.val = file.cell i.val file.count := tab_in _ _ u
  have x := (p.at_pin (p.inside d).1 (p.inside d).2).live i rfl
  refine ⟨?_,?_,?_⟩
  · rw [Refill.File.heads,tab_in _ _ u,t]
    exact x.head
  · rw [Refill.File.fees,tab_in _ _ u,t]
    exact x.price
  rw [Refill.File.towers,tab_in _ _ u,t]
  rfl

theorem LocalFolio.patched (p : LocalFolio file β X root π P B J pin G₀)
    (e : Marked X μ) (k : Proper n z) (R : ℕ) (Z : Grid F) :
    Patched n X z file P pin (patch n z μ (deck file R Z)) := by
  refine ⟨rfl,?_,?_⟩
  · intro i d
    dsimp only [Repair.printed,patch,piles,evalAt]
    simp only [tab_in _ _ i.isLt,(e i).mpr d,ite_true]
    exact p.active_entry d
  intro i d
  dsimp only [Repair.printed,patch,piles,evalAt]
  simp only [tab_in _ _ i.isLt,ite_eq_right (mt (e i).mp d)]
  exact ⟨k i,by simp⟩

namespace Patched
variable (v : Patched n X z file P pin z')
include v

theorem shade_eq : shade n z' = shade n z := by rw [shade,v.size];rfl

theorem head (i j : Fin n) (h : (Repair.printed z').2.1 i.val = j.val) :
    currentPin n z' i = j := by
  have t : z'.1.1.1.1.2.1 i.val < n := h.trans_lt j.isLt
  rw [currentPin,dite_eq_left t]
  exact Fin.ext h

theorem on_pin (h : i ∈ X) : currentPin n z' i = pin i := v.head _ _ (v.active i h).1

theorem off_pin (h : i ∉ X) : currentPin n z' i = currentPin n z i := v.head _ _ (v.other i h).1

theorem proper : Proper n z' := by
  intro i
  by_cases d : i ∈ X
  · rw [v.on_pin d];exact (v.active i d).1
  rw [v.off_pin d];exact (v.other i d).1

theorem off_fee (h : i ∉ X) : leafPrice n z' i = leafPrice n z i := by
  rw [leafPrice,leafPrice,startPrices,startPrices,v.off_pin h,(v.other i h).2.1,(v.other i h).2.2]

theorem active_fee (u : LocalFolio file β X root π P B J pin G₀) (h : i ∈ X) :
    leafPrice n z' i = π i := by
  rw [leafPrice,startPrices,v.on_pin h,(v.active i h).2.1,(v.active i h).2.2]
  exact ((u.at_pin (u.inside h).1 (u.inside h).2).past i rfl).2.symm

theorem named (u : LocalFolio file β X root π P B J pin G₀)
    (lab : ∀ i ∈ X, file.root i.val = (root i).val)
    (a : Named root (currentPin n z) (piles n z)) : Anchored root z' := by
  intro i
  change savedName (piles n z' i) ((Repair.printed z').2.1 i.val) 0 = _
  by_cases h : i ∈ X
  · rw [(v.active i h).1,(v.active i h).2.2,← lab i h]
    have w := (u.at_pin (u.inside h).1 (u.inside h).2).live i rfl
    rw [← w.head]
    exact Bound.initial_key _ _ _
  rw [(v.other i h).1,(v.other i h).2.2]
  exact a i

end Patched

end NR53.Repair.Actual.Middle.Veil
