import Rank2.OnlineBristle.Pivot
import Rank2.OnlineBristle.Stable

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineBristle
open Online Online.Ordinal
open Forest Elim Code Run Forest.Space Forest.Bristle OnlineThin Polynomial
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


open UniformForest
variable [DecidableEq J] {L : Type} {p : T → Code A Flag} {q : Finset J → Select A L}

theorem stable_filter (f : T → J) (hq : ∀ s, Stable (q s)) (l : List T) (s : Finset J) :
    Stable (filterBy f p q l s) := by
  induction l generalizing s with
  | nil => exact hq s
  | cons i l ih =>
    intro K _ _ h x
    rw [filterBy]
    obtain ⟨w,t,a,ht⟩ := ih (if ((p i).run h x).val then insert (f i) s else s) K h x
    refine ⟨_,_,a,UniformForest.Trace.branch (w:=w) (b:=t) (p i) ?_⟩
    split <;> rename_i he <;> simpa only [he,Bool.false_eq_true,↓reduceIte] using ht

variable [Fintype I] [Fintype J] [Address I] [Address J]

theorem stable_locate :
    Stable (locate (A:=A) (I:=I) (J:=J)) :=
  Stable.forward _ (stable_filter _ (fun _ => Stable.forward _ (Stable.atom _)) _ _)

theorem stable_identify (p : Elim.Solve I J) (y : Code A (Mat I J)) :
    Stable (identify p y) := by
  intro K _ _ h x
  let z := (.pair Code.arg (y.seq p) : Code A (Both A (Elim.Answer I J)))
  obtain ⟨w,t,i,ht⟩ := stable_locate (A:=A) (I:=I) (J:=J) K h (z.run h x).val
  have ha := UniformForest.Trace.after z ht
  have ht' := UniformForest.Trace.send (V:=fun _ : Thin.Choice J => A) h (z.run h x).val i Code.fst
  exact ⟨_,_,i,ha.bind (q:=fun i => Flow.send i Code.fst) ht'⟩

omit [DecidableEq J] [Fintype J] [Address J] in
theorem stable_select (C : UniformMM.Config) (n : ℕ) (y : Bank A I (Line m)) :
    Stable (select C n y) := by
  unfold select
  split
  · exact stable_identify (J:=Line m) (I:=I) (solver C n I (Line m)) (matrix y) 
  exact Stable.atom _

end Rank2.OnlineBristle

