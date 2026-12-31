import Rank2.Internal.Scan
import Rank2.Auto.Emit
import Rank2.OnlineLocal.Range

/-! A short-circuiting scan computes an ordinal only if its test is
reached. Products and sums use the same order as their source traces. -/
set_option autoImplicit false
namespace Rank2.Online
open Internal Merge.Formula OnlineLocal
variable {I : Type} [Numbered I] {A B : Wire} {a b d c : ℕ}

def Numbered.loop {P : List I → Type 1} (z : Unit → P [])
    (s : ∀ i (l : Guard (List I)), (Unit → P l.spec) → P (i::l.spec)) :
    P (indices I) :=
  Eq.mp (congrArg P (suffix_all Numbered.code.symm))
    (spanLoop Numbered.code.symm z s _ le_rfl)

namespace EC
variable {p : I → Code A Flag} {q : I → Code A B} {r : Code A B}

@[macro_inline] def scan [Fintype I]
    (e : ∀ i, EC (p i) c a) (f : ∀ i, EC (q i) c b) (g : Unit → EC r c d)
    (hc : a+max b d+1 ≤ c := by decide) : EC (Frag.seek p q r) c d :=
  Numbered.loop (P:=fun l => EC (Frag.seekList p q r l) c d)
    (fun _ => by rw [Frag.seekList]; exact g ())
    (fun i _ ih => by
      rw [Frag.seekList]
      exact ((e i).cond (fun _ => f i) ih hc).up (Nat.zero_le _))

@[macro_inline] def allTests
    (e : ∀ i, EC (p i) c a) (hc : a+1 ≤ c := by decide) :
    EC (Frag.every p) c 0 :=
  Numbered.loop (P:=fun l => EC (Frag.everyList p l) c 0)
    (fun _ => by rw [Frag.everyList]; exact EC.flag true (by omega))
    (fun i _ ih => by
      rw [Frag.everyList]
      exact (e i).cond ih (fun _ => EC.flag false (by omega)) (by omega))

variable {v : I → Code A Scalar}

@[macro_inline] def totalOrd (e : ∀ i, EC (v i) c a) (hc : a+1 ≤ c := by decide) :
    EC (Code.sumList v (indices I)) c 0 :=
  Numbered.loop (P:=fun l => EC (Code.sumList v l) c 0)
    (fun _ => by rw [Code.sumList]; exact EC.lit false (by omega))
    (fun i _ ih => by rw [Code.sumList]; exact (e i).add (ih ()) (by omega))

@[macro_inline] def productOrd (e : ∀ i, EC (v i) c a) (hc : a+1 ≤ c := by decide) :
    EC (Frag.prodF v) c 0 :=
  Numbered.loop (P:=fun l => EC (Frag.prodList v l) c 0)
    (fun _ => by rw [Frag.prodList]; exact EC.lit true (by omega))
    (fun i _ ih => by rw [Frag.prodList]; exact (e i).mul (ih ()) (by omega))

end EC
end Rank2.Online

