import NR15.Tier.PzFinal
import NR15.Tier.KiRoot
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
open Contacts Finset
open NR53.Branched Rescan.Period Rescan.Period.Partition Phys Wedge Wedge.Recover
open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested
open Matrix Skew
open scoped Classical
variable {n : ℕ} {F : Type} [Field F] [DecidableEq F]
  {α : Structure (Fin n)}
  {π f σ : Fin n → ℤ} {root pin ρ : Fin n → Fin n}
  {s : Fin n → Bool} {r : Bool}
  {P : FamilyOut F (Fin n)}
  {A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
  {A : Form F (Fin n → F)} {i j : Fin n}

namespace Fast
variable {u : Supply F} {k l t p : ℕ} {a b : Fin n}
  {w x y z : Fin u.1.2.1}

open NR53.Postorder Split.Pages Split.Pages.Compressed
open Phys.Bands
variable {c d : Fin k} {I : Type*} {T : I → ℝ}

namespace Segments
variable {r₀ : Fin (ends u).1}

open Phys.Reader.Collect.Balance
variable {M : Mem (Front.Pile F)} {j : Fin (ends u).1} {i : Fin n}

variable {h : Plan n u} {g : Positive n u} {rack : Rack F}

variable {D : I → ℕ}


theorem outside (a : ℕ) (e : u.1.1 ≤ a) :
    (make (skin u,M)).1 a = (run u u.1.2.1).1 a ∧
    (make (skin u,M)).2.1 a = (run u u.1.2.1).2.1 a := by
  let z := detail (state u M)
  change (factory z (state u M).2.1.1).1 a = _ ∧ (factory z (state u M).2.1.1).2.1 a = _
  rw [ends_state]
  cases s : (ends u).1 with
  | zero =>
    have f := last u
    rw [s] at f
    rw [← f]
    exact ⟨rfl,rfl⟩
  | succ j =>
    have q := limit (u:=u) ⟨j,by omega⟩
    cases r : u.1.2.1 with
    | zero => omega
    | succ t =>
      let x : Stage F := (z,j,factory z j)
      change x.writeLabels a = label u t (run u t) a ∧
        x.writePrices a = prices u t (run u t) a
      have d : x.width ≤ a := e
      rw [Stage.writeLabels,Stage.writePrices,label,prices,tab_out _ _ d,tab_out _ _ d,
        tab_out _ _ e,tab_out _ _ e]
      exact ⟨rfl,rfl⟩

theorem owner_fee (h : Plan u.1.1 u) (g : Positive u.1.1 u) (m : Uses u.1.1 u.1.2 M)
    (d : ∀ t < u.1.2.1, Shaped u.1.1 u t) :
    (make (skin u,M)).1 = (run u u.1.2.1).1 ∧
    (make (skin u,M)).2.1 = (run u u.1.2.1).2.1 := by
  have p := (perfect h g m d).1
  constructor <;> funext a <;> by_cases e : a < u.1.1
  · exact p.labels ⟨a,e⟩
  · exact (outside _ (le_of_not_gt e)).1
  · exact p.prices ⟨a,e⟩
  · exact (outside _ (le_of_not_gt e)).2

end Segments
end Fast
end NR53.Recovery.Mid.Fir
