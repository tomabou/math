import Rank2.OnlinePrime.Service
import Rank2.Prime.VoltFirst
import Rank2.Auto.Continuation
import Rank2.Online.Descend

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePrime
open Online Internal _root_.Rank2.Prime
open _root_.Rank2.Prime.Scan _root_.Rank2.Prime.Scan.Voltage
variable {d m : ℕ} {A B : Wire}

private theorem written {I : Type} [DecidableEq I] (p : Code A (Table I B))
    (q : Code A (Addr I)) (r : Code A B) : AtLeast (p.write q r) 1 := by
  intro K _ _ h x
  rw [Code.run]
  simp only [Run.bind_work,Run.step]
  omega

def writeEC (d : ℕ) (i : Fin m) : EC (writeF (d:=d) i) 8192 256 := by
  emit_ec

def walkEC (d m : ℕ) : EC (potential d m) budget 16 :=
  descend (P:=fun k => ∀ hk : k ≤ m, EC (walk d k hk) budget 16)
    (fun _ _ => by rw [walk]; emit_ec)
    (fun k ih hk => by
      rw [walk]
      exact (ih () (Nat.le_of_succ_le hk)).keepWork (writeEC d ⟨k,hk⟩)
        (written _ _ _) (by decide) (by decide)) m le_rfl

def consistentEC (d : ℕ) (i : Fin m) : EC (consistent d i) budget 8 := by
  emit_ec [@EC.allTests]

@[macro_inline] def inspectEC {u v : ℕ} {f : Fin m → Test d m} {ok : Test d m}
    (yes : ∀ i, EC (f i) budget u) (no : Unit → EC ok budget v)
    (hc : 8+max v u+1 ≤ budget) : EC (Voltage.inspect f ok) budget v :=
  descend (P:=fun k => ∀ hk : k ≤ m, EC (front f ok k hk) budget v)
    (fun _ _ => by rw [front]; exact no ())
    (fun k ih hk => by
      rw [front]
      exact ((consistentEC d _).cond (fun _ => ih () (Nat.le_of_succ_le hk))
        (fun _ => yes _) hc).up (Nat.zero_le _)) m le_rfl

end Rank2.OnlinePrime

