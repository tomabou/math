import UActive
import URank

/-!
# Composition of the scalar program

Input activation calls output activation on the input-live part. The
second loop then invokes the all-active solver on a padded network.
The grid is an array of scalar addresses shared by the three levels.
-/
open Fintype
set_option autoImplicit false
namespace SymbolicRank.Uniform
open Activation
variable {I F : Type} [Ix I] [DecidableEq I] {q : ℕ}

namespace Job

def middle (N : ℕ) (G : Fin q → Slot) (h42 : 42 ≤ q) : LocalSolver I :=
  layer N G true (active N G h42)

def scalar (N : ℕ) (G : Fin q → Slot) (h42 : 42 ≤ q) : ScalarJob I :=
  fun r => layer N G false (middle N G h42) r (fun _ => true)

end Job

def scalarFee (N : ℕ) := layerFee N (layerFee N (activeFee N))

theorem scalarFee_bound (N : ℕ) : scalarFee N ≤ 10^28 * (N+1)^11 := by
  unfold scalarFee layerFee passFee moveFee roundFee terminalFee legalFee lineFee activeFee tinyFee
  ring_nf
  omega

namespace Checks
variable [Fintype I] [Field F] [Height F] [DecidableEq F] [Infinite F]
    {s : Tape F} {g : Fin q → F} {G : Fin q → Slot} {N B L : ℕ}

theorem middle (hn : card I ≤ N) (hq : max 42 (Net.gridLimit I+1) ≤ q)
    (qbound : q ≤ 256*(N+1)^3)
    (hg : s.Vec G g L) (ig : Function.Injective g) :
    SolvesOn s (I := I) (Job.middle N G ((le_max_left _ _).trans hq)) false B
      (intermediate N L) (layerFee N (activeFee N)) (midHeight N B L) := by
  intro t st r p S hp target
  have ready : p.Ready true (inside S) := fun _ => target.1
  have pos : 1 ≤ request N B L (tinyOut N L) := by unfold request probeHt; omega
  exact layer hn (max_le_iff.mp hq).2 qbound hp (hg.use st) ig
    (active hn hq qbound pos (hg.use st) ig) ready

theorem scalar (hn : card I ≤ N) (hq : max 42 (Net.gridLimit I+1) ≤ q)
    (qbound : q ≤ 256*(N+1)^3)
    (hg : s.Vec G g L) (ig : Function.Injective g) :
    ScalarChecks s (I := I) (Job.scalar N G ((le_max_left _ _).trans hq)) B
      (scalarOut N L) (scalarFee N) (scalarHeight N B L) := by
  intro t st r p hp
  have ready : p.Ready false (inside (fun _ => true)) := fun e => by contradiction
  refine (layer hn (max_le_iff.mp hq).2 qbound hp (hg.use st) ig
    (middle hn hq qbound (hg.use st) ig) ready).map ?_
  rintro u _ (_|v) ans
  · have eq : inside (fun _ : I => true) = fun _ => True := funext fun _ => propext (iff_true_intro rfl)
    change ¬ p.N (inside (fun _ => true)) at ans
    rw [eq] at ans
    exact ans
  · obtain ⟨x,hv,_,test⟩ := ans
    exact ⟨x,hv,test⟩

variable {m Y H : ℕ}

private theorem request_le {B' Y' : ℕ} (hN : m ≤ N) (hb : B ≤ B') (hy : Y ≤ Y') (L : ℕ) :
    request m B L Y ≤ request N B' L Y' := by
  unfold request probeHt translated base output used width moveHeight
  gcongr

private theorem peak_le {B' Y' H' : ℕ} (hN : m ≤ N) (hb : B ≤ B') (hy : Y ≤ Y')
    (hh : H ≤ H') (L : ℕ) :
    Activation.peak m B L Y H ≤ Activation.peak N B' L Y' H' := by
  unfold Activation.peak testHt lineHt probeHt translated base output used width moveHeight
  gcongr

private theorem scalarHeight_le (hN : m ≤ N) (B L : ℕ) :
    scalarHeight m B L ≤ scalarHeight N B L := by
  have hi : intermediate m L ≤ intermediate N L := by
    unfold intermediate output used width tinyOut
    gcongr
  have ht := tinyOut_mono hN (le_refl L)
  have hr := request_le hN (le_refl B) hi L
  exact peak_le hN le_rfl hi (peak_le hN hr ht
    (hTiny_mono hN (request_le hN hr ht L) le_rfl) L) L

/-- The scalar loops have m blocks. Their callers retain the common
dimension N for the height budget of a complete rank pass. -/
theorem scalarForRank (hm : card I ≤ m) (hN : m ≤ N)
    (hq : max 42 (Net.gridLimit I+1) ≤ q) (qbound : q ≤ 256*(m+1)^3)
    (hg : s.Vec G g L) (ig : Function.Injective g) :
    ScalarChecks s (I := I) (Job.scalar m G ((le_max_left _ _).trans hq)) B
      (scalarOut N L) (scalarFee m) (scalarHeight N B L) := by
  intro t st r p hp
  have small : scalarOut m L ≤ scalarOut N L := by
    unfold scalarOut intermediate output used width tinyOut
    gcongr
  refine ((scalar hm hq qbound hg ig t st r p hp).mono le_rfl
    (scalarHeight_le hN B L)).map ?_
  rintro u _ (_|v) ans
  · exact ans
  · obtain ⟨x,hv,test⟩ := ans
    exact ⟨x,hv.mono small,test⟩

end Checks
end SymbolicRank.Uniform
