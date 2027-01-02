import NR15.Tier.PrCompile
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
variable {c : Fin k} {I : Type*} {T : I → ℝ}

namespace Segments
variable {r₀ : Fin (ends u).1}

open Phys.Reader.Collect.Balance
variable {M : Mem (Front.Pile F)} {j : Fin (ends u).1} {i : Fin n}



variable (h : Plan n u) (g : Positive n u) (m : Uses n u.1.2 M)
  (d : ∀ t < u.1.2.1, Shaped n u t)
include h g m d

theorem built (v : t ≤ (ends u).1) :
    Produced h g M (beginAt u t) (factory (detail (state u M)) t) := by
  induction t with
  | zero =>
    have q : beginAt u 0 = 0 := by simp [beginAt,prior]
    rw [q]
    exact ⟨begin_certified h g,fun w l => False.elim (Nat.not_lt_zero _ l)⟩
  | succ t ih =>
    rw [next]
    exact (ih (Nat.le_of_succ_le v)).step (j:=⟨t,v⟩) m d

theorem perfect : Produced h g M u.1.2.1 (make (skin u,M)) := by
  change Produced h g M _ (factory (detail (state u M)) (state u M).2.1.1)
  have q := built h g m d (t:=(ends u).1) le_rfl
  rw [last] at q
  rw [ends_state]
  exact q

theorem saved : Saved (schedule h g) (make (skin u,M)).2.2.2 (picks u M) := by
  have z := perfect h g m d
  exact ⟨fun w => (z.2 w w.isLt).1,fun w _ => (z.2 w w.isLt).2,
    fun _ _ e q i a b => picked h g e q i a b,
    fun _ _ _ e _ _ _ => congrFun (retained e) _⟩

def kit : Kit n u := ⟨_,schedule h g,_,_,saved h g m d⟩

end Segments
end Fast
end NR53.Recovery.Mid.Fir
