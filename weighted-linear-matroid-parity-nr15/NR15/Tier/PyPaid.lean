import NR15.Tier.PxFuse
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


theorem emit_bound (g : Positive n u) (j : Fin (ends u).1) :
    (stage u M j rack).last < (stage u M j rack).length := by
  rw [at_last]
  exact limit j

set_option maxHeartbeats 1300000 in
theorem fixed_write :
    Fixed F (fun v : (Compiled F × ℕ) × Recovery.Book F =>
      v.1.1.write v.1.2 v.2) := by
  have a : Fixed F (fun v : (Compiled F × ℕ) × Recovery.Book F =>
      versionAt v.1.1 (v.1.1.1.base+v.1.2)) := by
    dsimp only [versionAt,center,Stage.trail,Stage.clockCard,Stage.atTime,
      Stage.head,Stage.width,Stage.base,prior,Stage.raw,Stage.r]
    wireStep
  have q : Fixed F (fun v : (Compiled F × ℕ) × Recovery.Book F =>
      (v.1.1.1.width,v.1.1.2.2.1)) := by dsimp only [Stage.width,Stage.raw];wireStep
  have t : Fixed F (fun v : (Compiled F × ℕ) × Recovery.Book F =>
      2*(v.1.1.1.base+v.1.2)) := by dsimp only [Stage.base,prior];wireStep
  exact (Fixed.var.snd.put t a).put (t.inc (.num 1)) (q.seq Packing.fixed_junction)

theorem paid_emit (x : I → Compiled F) (v : ∀ i, Good (x i).1 (D i) (T i))
    (p : ∀ i, (x i).1.last < (x i).1.length) :
    Paid F x (fun i => (x i).emit) T := by
  have a : Fixed F (fun v : Compiled F => v.1.last+1-v.1.base) := by
    dsimp only [Stage.base,Stage.last,prior];wireStep
  refine a.payScan Fixed.var.fst.snd.snd.snd.snd.snd fixed_write x
    (fun i => (v i).large) ?_
  intro i
  have h : (x i).1.last+1-(x i).1.base ≤ (x i).1.length := by have := p i;omega
  exact (Nat.cast_le.mpr h).trans (le_trans
    (le_add_of_nonneg_left (Nat.cast_nonneg _)) (v i).both)

theorem paid_finishStage (x : I → Stage F) (v : ∀ i, Good (x i) (D i) (T i))
    (p : ∀ i, (x i).last < (x i).length) :
    Paid F x (fun i => finishStage (x i)) T := by
  have e := (paid_compile x v).seq (paid_emit _ v p)
  exact (Paid.input.pair e).seq (paid_frame _ v)

end Segments
end Fast
end NR53.Recovery.Mid.Fir
