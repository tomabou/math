import Rank2.OnlinePhase.Finish
import Rank2.Auto.Emit

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePhase
open Online Online.Ordinal
open Forest Forest.Epoch Forest.Epoch.Loop UniformForest OnlineAssets OnlineSchedule
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s p t v l u r : ℕ} {f : Rates} {j : Design m n p} {U : Assets f d m p}


open Numerical

abbrev Begin (U : Assets f d m p) (j : Design m n p) (c b : ℕ) :=
  ∀ z : UniformForest.State m p, FF' (openFirst z.model U j)
    (Option.map UniformForest.State.model) c b

def start (d m n p : ℕ) : EC (Numerical.prepare d m n p) 2048 128 := by
  unfold Numerical.prepare;emit_ec

@[macro_inline] def initial (e : Begin U j c b) :
    FF' (openFirst (Memory.empty m p) U j) (Option.map UniformForest.State.model) c
      (b+32*(m+1)+1) := by
  let a := UniformForest.State.empty m p
  have he := UniformForest.State.empty_ok m p
  exact (FF'.charge a (b:=32*(m+1)) ⟨he.work,Nat.eq_zero_of_le_zero he.peak⟩
    (e a.val)).relabel (by unfold a; rw [he.val])

@[macro_inline] def recoverPoint (d m n p : ℕ) (w : Option (UniformForest.State m p)) :
    EC (Numerical.recover d m n p (w.map UniformForest.State.model)) c 8 := by
  cases w with
  | none => exact EC.snd.pad
  | some _ => exact (EC.snd.seq (EC.snd.seq EC.fst)).pad

@[macro_inline] def numerical (e : Begin U j c b) (hc : 2048 ≤ c) :
    EC (Numerical.phase U j) c (b+32*(m+1)+200) := by
  let a := (start d m n p).mono hc le_rfl
  refine (a.keep (finish (yes:=Numerical.recover d m n p) (initial e)
    ((EC.snd.seq EC.fst).pad (show 3 ≤ 8 by decide)) (recoverPoint d m n p))).pad ?_
  omega

end Rank2.OnlinePhase

