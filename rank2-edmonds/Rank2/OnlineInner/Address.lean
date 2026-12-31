import Rank2.OnlineInner.Sample
import Rank2.Internal.Catch

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Star Internal.Star.Plan
variable {m d k L c a b : ℕ} {A B : Wire}


@[macro_inline] def fiveEC {p q r s t : Code A B} {u v w : ℕ}
    (e : EC p permit a) (f : EC q permit b) (g : EC r permit u)
    (h : EC s permit v) (l : EC t permit w) (i : Fin 5) :
    EC (![p,q,r,s,t] i) permit (a+b+u+v+w) := by
  refine Fin.cases (e.up (by omega)) (fun x => ?_) i
  refine Fin.cases (f.up (by omega)) (fun y => ?_) x
  refine Fin.cases (g.up (by omega)) (fun z => ?_) y
  refine Fin.cases (h.up (by omega)) (fun u => ?_) z
  exact Fin.cases (l.up (by omega)) (fun x => Fin.elim0 x) u

namespace Names
variable {P : Code A (WireP m)}

@[macro_inline] def quartet (e : EC P permit a)
    (d : Labels m) (j : Fin 4) (h : a+64 ≤ permit) : EC (fourAt P d j) permit 0 := by
  rcases d with ⟨i,k,l,s⟩|⟨⟨t,b⟩,l⟩|⟨t,l⟩|x
  · rw [fourAt];emit_ec [e,@fourEC]
  · cases b <;> rw [fourAt] <;>
      simp only [ite_true,ite_false,Bool.false_eq_true] <;> emit_ec [e,@fourEC]
  · rw [fourAt];emit_ec [e,@fourEC]
  · rw [fourAt];emit_ec [e]

@[macro_inline] def lookEC (e : EC P permit a)
    (d : Star.Query m) (j : Fin 4) (h : a+64 ≤ permit) : EC (look P d j) permit 0 := by
  unfold look
  split <;> emit_ec [e,@fourEC,@quartet]

@[macro_inline] def fiveAtEC {r : SiteAddr A m} (e : EC P permit a)
    (f : EC r permit b) (d : Star.Query m) (j : Fin 5) (h : a+64 ≤ permit) :
    EC (fiveAt P r d j) permit b := by
  emit_ec [e,f,@lookEC,@fiveEC]

end Names

end Rank2.OnlineInner
