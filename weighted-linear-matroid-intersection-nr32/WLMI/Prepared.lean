import WLMI.Generator.StageDimensions
import WLMI.Generator.SetupStart

/-!
# Compiling an instance with no external tables or dimension advice

The input of the compiler consists of two indices. Its program is fixed
before either index or the scalar type has been chosen.
-/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

open Twin (RawCode)
open LV WLMI.Uniform Epilogue

variable {r n : ℕ}

def dimensions : Zone :=
  ⟨ℕ × ℕ,Start.pairTag,id,fun x => Nat.clog 2 (max x.1 x.2)+2,
    fun x => quota x.1 x.2,fun _ => Nat.le_add_left ..,fun _ => by
      unfold quota; split
      · exact Nat.mul_pos (by omega) (by omega)
      · exact le_rfl⟩

theorem initial : Request dimensions Prod.fst Prod.snd := by
  have h (i : dimensions) : max i.1 i.2 ≤ 2^dimensions.S i := by
    exact (Nat.le_pow_clog (by decide : 1 < 2) _).trans (Nat.pow_le_pow_right (by decide)
      (Nat.le_add_right ..))
  exact ⟨fun _ _ => rfl,
    ⟨(Makes.params dimensions).fst,⟨_,Short.scale,fun i => (le_max_left ..).trans (h i)⟩⟩,
    ⟨(Makes.params dimensions).snd,⟨_,Short.scale,fun i => (le_max_right ..).trans (h i)⟩⟩,
    Allows.weight dimensions⟩

def work (k r n : ℕ) := 28*max r n + 15 + quota r n * (Nat.clog 2 (max r n) + 2)^k

theorem prepared :
    ∃ (C d D k : ℕ) (p : Compiler), ∀ r n : ℕ,
      (p.run (r,n)).2 ≤ work k r n ∧
      Implements (p.run (r,n)).1 r n
        (budget C d (max 1 n) (max 1 r)) (D * max 1 n * (max 1 r)^3) := by
  obtain ⟨R,e⟩ := equip
  obtain ⟨s,⟨q,hq,b⟩,hs⟩ := initial.all e
  obtain ⟨k,bk⟩ := b.bound
  refine ⟨meanCost R,R.exponent+1,worstCost R,k,Start.setup.seq q,fun r n => ?_⟩
  have hi : (Start.setup.run (r,n)).1 = dimensions.data (r,n) := (Start.setup_ok r n).1
  change (Start.setup.run (r,n)).2 + (q.run (Start.setup.run (r,n)).1).2 ≤ work k r n ∧
    Implements (q.run (Start.setup.run (r,n)).1).1 r n _ _
  rw [hi]
  refine ⟨Nat.add_le_add (Start.setup_ok r n).2 (bk (r,n)),?_⟩
  erw [hq (r,n)]
  exact (hs (r,n)).1

end WLMI.Setup
