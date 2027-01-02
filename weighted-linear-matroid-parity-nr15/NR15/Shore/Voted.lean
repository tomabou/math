import NR15.Shore.Code
import NR15.Shore.Trim
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High.Logbook

open NR53 NR15 Finset
open scoped Classical
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar
variable {F : Type} [Field F] [DecidableEq F] {n k l a b t s : ℕ}
  {i j : Fin n} {f g : Replace.Packet F}
  {p q : Pile F} {x y : Cabinet F}
local notation "P" => Old.area n f

open NR53.Phys.Bands
local notation "U" => Prod.fst f

local notation "Q" => Old.area n g
local notation "V" => Prod.fst g
open NR53.Repair.Actual.Middle NR53.Branched.Rescan.Renew NR53.Wedge
variable {d r m : ℕ} {out : Raise.Done F} {labels : Mem ℕ} {v₀ : Grid F}
  {α : Spin.Structure (Fin n)} {π σ χ : Fin n → ℤ} {B : FamilyOut F (Fin n)}
  {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {θ : Bool}

open NR53.Wedge.Spin NR53.Wedge.Spin.Fold
variable {cap : Fin n → ℕ} {f' : Replace.Packet F} {μ : Fin n → Prop} {X Y : Refill.File F}


variable [NeZero n]

def region (g : Replace.Packet F) (cap : Fin n → ℕ) (d : ℕ) : Set ℕ :=
  {k | k < g.1 ∧ ∀ i ∈ Old.area n g k, count g i k + d ≤ cap i}

namespace Floors

theorem renew (h : Floors f g cap d) (p : 0 < d)
    (v : Passage n g f' (region g cap d)) (o : Pine.Shape n f') : Floors f f' cap d := by
  refine ⟨h.left,o,h.fits,h.uniform,?_⟩
  intro k y i m z
  obtain ⟨l,c⟩ := h.link y m z
  have e : l ∈ region g cap d :=
    ⟨c.right,fun j a => by
      rw [← c.count _ (c.mem.mpr a)]
      exact h.uniform y m p z _ (c.mem.mpr a)⟩
  exact ⟨l,c.trans (v.coupled e c.right)⟩

theorem fair (h : Floors X.tape Y.tape cap d) (p : 0 < d)
    (x : Legal n X.tape) (y : Legal n Y.tape) (s : Sorted n Y.tape)
    (r : ∀ k < X.count, Pine.Earlier n X.tape (Old.area n X.tape k) X.count)
    (v : ∀ k < X.count, Wins X n k ∧ Narrow X n k)
    (e : ∀ i, d ≤ cap i → X.table.2 i.val = Y.table.2 i.val) :
    Initial Y n (region Y.tape cap d) := by
  refine ⟨fun _ q => q.1,?_,?_⟩
  · intro l b k u i m g
    exact ⟨u.trans b.1,fun j a => h.constant p g le_rfl
      ((Nat.add_le_add_right (mono _ _ u.le) _).trans (b.2 i m)) a⟩
  intro l b
  obtain ⟨i,m,_⟩ := y.named l b.1
  obtain ⟨k,c⟩ := h.inverse m (b.2 i m) p
  have w : ∀ j ∈ Old.area n X.tape k, count X.tape j k + d ≤ cap j := by
    intro j g
    rw [c.count _ g]
    exact b.2 j (c.mem.mp g)
  exact Pine.pair_rules ⟨x,r k c.left⟩ ⟨y,(Pine.fromSorted (y.valid s)).2⟩ h.left h.right
    c.left c.right ⟨c.area,c.data⟩ (h.echo c w)
    (fun j g => e _ ((Nat.le_add_left ..).trans (w j g))) (v k c.left)

end Floors

end NR15.Root.High.Logbook
