import Rank2.OnlineDelay.Shift
import Rank2.Auto.Emit

/-! Concrete execution of the thin multiplications and inversions.
The final rank test scans the n by 2s strip in key order. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineDelay
open Online OnlineRect Forest Forest.Stripe Meso Meso.Strip
variable {m n p s M N : ℕ}

def testEC (n s : ℕ) : EC (Strip.flagCheck n s) 65536 8 := by
  unfold Strip.flagCheck
  refine (EC.anyAll (c:=65536) (a:=0) (fun i => ?_) ?_).up ?_
  · change EC _ (65536-5) 0
    emit_ec
  · simp only [Auto.feeProd,Auto.feeFin];omega
  · simp only [Auto.feeProd,Auto.feeFin];omega

def squareEC (z : Schemes) (m n p s M N : ℕ) :
    EC (tools z m n p s M N).square 65536 1024 :=
  (small z.mul N).rowsEC (fun _ => steps N M) _ _ _ (by decide)
    (by simp only [Auto.feeProd,Auto.feeFin];omega)

def leftEC' (z : Schemes) (m n p s M N : ℕ) :
    EC (tools z m n p s M N).left 65536 1024 :=
  (small z.mul N).rowsEC (fun _ => steps N M) _ _ _ (by decide)
    (by simp only [Auto.feeProd,Auto.feeFin];omega)

def coreEC' (z : Schemes) (m n p s M N : ℕ) :
    EC (tools z m n p s M N).core 65536 1024 :=
  (small z.mul N).rowsEC (fun _ => steps N M) _ _ _ (by decide)
    (by simp only [Auto.feeProd,Auto.feeFin];omega)

def rightEC' (z : Schemes) (m n p s M N : ℕ) :
    EC (tools z m n p s M N).right 65536 1024 :=
  (small z.mul N).sumEC _ _ _ (steps N M) (by decide)
    (by simp only [Auto.feeProd,Auto.feeFin];omega)

def denEC (z : Schemes) (m n p s M N : ℕ) :
    EC (tools z m n p s M N).den 65536 1024 :=
  OnlineThin.solverEC z.solve N _ _
    (by simp only [Auto.feeProd,Auto.feeFin];omega)
    (by simp only [Auto.feeProd,Auto.feeFin];omega)

def rowEC (z : Schemes) (m n p s M N : ℕ) :
    EC (tools z m n p s M N).row 65536 1024 :=
  OnlineThin.solverEC z.solve N _ _
    (by simp only [Auto.feeProd,Auto.feeFin];omega)
    (by simp only [Auto.feeFin];omega)

def inverseEC (z : Schemes) (n p M N : ℕ) (σ : Fin s ↪ Fin m) :
    EC (inverseStep (tools z m n p s M N) σ) 65536 3200 := by
  emit_ec [squareEC,denEC]

def compressEC (z : Schemes) (m n p s M N : ℕ) :
    EC (compress (tools z m n p s M N)) 65536 2200 := by
  emit_ec [rightEC',rowEC]

def shiftEC (z : Schemes) (n p : ℕ) (σ : Fin s ↪ Fin m) :
    EC (shift z n p σ) 65536 16384 := by
  emit_ec [@inverseEC,compressEC,leftEC',coreEC',testEC]

end Rank2.OnlineDelay
