import ULayer
import UQuick
import UTinySolve

/-!
# Solving on the live support

Padding keeps each original block at its own address. After the call,
a single tabulation zeroes all dummy coordinates in the witness.
-/
open Fintype
set_option autoImplicit false
namespace SymbolicRank.Uniform
open Activation
variable {I F : Type} [Ix I] [DecidableEq I] {q : ℕ}

namespace Job
def active (N : ℕ) (G : Fin q → Slot) (h42 : 42 ≤ q) : LocalSolver I :=
  fun r S => do
    if ← quick r S then return none
    match ← tiny N (r.pad S) G h42 with
    | none => return none
    | some v =>
      let a ← tab (fun i => pure (if S i then v i else 0))
      return some a
end Job

def activeFee (N : ℕ) := 10^4*(N+1)^2 + (tinyFee N + (N*12 + 2))

namespace Checks
variable [Fintype I] [Field F] [Height F] [DecidableEq F] [Infinite F]
    {s : Tape F} {g : Fin q → F} {G : Fin q → Slot} {N B L : ℕ}

theorem active (hn : card I ≤ N) (hq : max 42 (Net.gridLimit I+1) ≤ q)
    (qbound : q ≤ 256*(N+1)^3) (pos : 1 ≤ B)
    (hg : s.Vec G g L) (ig : Function.Injective g) :
    SolvesOn s (I := I) (Job.active N G ((le_max_left _ _).trans hq)) true B
      (tinyOut N L) (activeFee N) (hTiny N B L) := by
  intro t st r p S hp target
  unfold Job.active
  have small : 10*B+10 ≤ hTiny N B L := by
    unfold hTiny Tiny.localHeight Tiny.translated
    have a : B+1 ≤ moveHeight N (Tiny.starting N B L) := by
      unfold Tiny.starting moveHeight
      exact (show B+1 ≤ B + tinyOut N L + 1 by omega).trans
        (Nat.le_mul_of_pos_left _ (by positivity))
    omega
  refine (quick hp S).bind' (d := tinyFee N + (N*12+2)) (by unfold activeFee; gcongr) small ?_
  rintro d td (_|_) ready
  case true => exact .done (ready rfl)
  refine (tiny N hn hq qbound ((hp.use td).pad S pos) (hg.use (st.trans td)) ig
    (Padding.active p S target)).bind' (d := N*12 + 2) le_rfl le_rfl ?_
  rintro u tu (_|v) a
  · exact .done (Padding.absent p S a)
  obtain ⟨x,hv,hit⟩ := a
  refine (vec (s := u) (b := tinyOut N L) (c := 0)
    (f := fun i => pure (if S i then v i else 0)) (v := clip S x) ?_).bind'
    (d := 0) (by omega) le_rfl ?_
  · intro i w uw
    apply Checks.done
    by_cases hi : S i
    · simpa only [clip,if_pos hi] using (hv i).use uw
    · simpa only [clip,if_neg hi] using w.zero.mono (show 1 ≤ tinyOut N L by unfold tinyOut; omega)
  · exact fun _ _ _ hv' => .done ⟨_,hv',clip_on S x,(Padding.scalar p S x).mp hit⟩
end Checks
end SymbolicRank.Uniform
