import Rank2.OnlineBatch.AugmentEmpty
import Rank2.Large.DenseFamily

/-! Pivoting on a dense short panel. The pivot space may be empty.
Every nonempty visit checks the entire range in address order. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing
variable {E I : Type} [Fintype E] [Fintype I] [DecidableEq E] [Address E]
    [Address I] [Listing E] [Listing I] {c : ℕ}

@[macro_inline] def denseTest (x : I) (j : E) (hc : 4 ≤ c := by decide) :
    EC (Dense.test x j) c 0 := by emit_ec

@[macro_inline] def rotate (x : I) (j : E) (hc : fee E+fee I+6 ≤ c := by decide) :
    EC (Dense.rotate x j) c (fee E+1) := by emit_ec

omit [Address I] [Listing E] [Listing I] in
theorem step_price (J : Finset E) (x : I) :
    Toll (Dense.step Finset.univ J x) (Fintype.card E) := by
  unfold Dense.step
  refine Toll.bind (n:=0) (Toll.scanAll _) ?_
  rintro (_|j)
  · exact Toll.ret _
  exact Toll.exec _ (AtLeast.none _)

@[macro_inline] def pivotInsert (J : Finset E) (x : I) (j : E)
    (hc : fee E+fee I+8 ≤ c := by decide) :
    EF (Flow.exec (Dense.rotate x j) (insert j J)) c (fee E+1+1+1+1) := by
  refine EF'.mono (c:=c-1+1) ?_ (by omega) le_rfl
  refine EF'.prepareEq (view:=id) (c:=c-1) (fun _ => addFresh j J)
    (addFresh_eq j J) (addFresh_work j J) rfl ?_ ?_
  · intro H hH
    rw [← hH]
    exact EF.exec (rotate x j (by omega)) H
  exact Toll.exec _ (AtLeast.weaken (AtLeast.tab _) (Finset.card_le_univ _))

@[macro_inline] def denseStep (J : Finset E) (x : I)
    (hc : fee E+fee I+8 ≤ c := by decide) :
    EF (Dense.step Finset.univ J x) c (1+fee E+1+(fee E+1+1+1+1)+1) := by
  unfold Dense.step
  refine EF'.bind (view:=id) (a:=1+fee E+1) (b:=fee E+1+1+1+1) ?_ ?_
  · exact EF.scanAll (fun i => denseTest x i (by omega)) (by omega)
  rintro (_|j)
  · exact (EF.ret _).mono le_rfl (by omega)
  exact pivotInsert J x j hc

omit [Address I] [Listing E] [Listing I] in
theorem run_price (l : List I) (J : Finset E) (hp : 0 < Fintype.card E) :
    Toll (Dense.run Finset.univ l J) l.length := by
  induction l generalizing J with
  | nil => exact Toll.ret _
  | cons i l ih =>
    rw [Dense.run,List.length_cons]
    exact Toll.weaken (Toll.bind (step_price J i) ih) (by omega)

omit [Address I] [Listing E] [Listing I] in
theorem run_empty [IsEmpty E] (l : List I) (J : Finset E) :
    Dense.run Finset.univ l J = (Flow.ret J : Flow (Mat E I) _ _) := by
  have he : ordered (Finset.univ : Finset E) = [] := by
    rw [← List.length_eq_zero_iff,length_ordered,Finset.card_univ,Fintype.card_eq_zero]
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [Dense.run,Dense.step,he,Flow.seekAll]
    exact ih

@[macro_inline] def denseRun (l : List I) (J : Finset E) (hp : 0 < Fintype.card E)
    (hc : 3*fee E+fee I+16 ≤ c := by decide) :
    EF (Dense.run Finset.univ l J) c 1 :=
  descendList (P:=fun xs => ∀ H, EF (Dense.run Finset.univ xs H) c 1)
    (fun _ H => by rw [Dense.run];exact EF.ret H)
    (fun i _ next H => by
      rw [Dense.run]
      exact EF'.visit (denseStep (c:=fee E+fee I+8) H i le_rfl)
        (fun H' => next () H') (AtLeast.weaken (Toll.finish (step_price H i)) hp)
        (by omega)) l J

@[macro_inline] def denseList (l : List I) (J : Finset E)
    (hc : 3*fee E+fee I+16 ≤ c := by decide) :
    EF (Dense.run Finset.univ l J) c 2 :=
  EF'.guard E (fun _ => by rw [run_empty];exact EF.ret _)
    (fun hp => denseRun l J hp hc)

end Rank2.Online.Batch
