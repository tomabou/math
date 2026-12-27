import WLMI.PivotBits.TraceCertain

/-!
# The summation command in the actual coefficient and matrix code
The arbitrary-accumulator premise covers interrupted partial folds.
-/
noncomputable section
namespace WLMI.PivotBits.TraceCheck
open WLMI.Twin WLMI.History WLMI.BodyHeight WLMI.Model
variable {k n : ℕ} {x : V} {a b : Twin.Tree}

/-- Every iteration receives a legal index. The accumulator is unrestricted. -/
theorem fold_all (ha : OK k a x)
    (hb : ∀ i : Fin n, ∀ y, OK k b (.prod x (.prod (.nat i.val) y))) :
    OK k (.fold n a b) x := by
  let f := fun (i : Fin n) (y : V) => observe b (.prod x (.prod (.nat i.val) y))
  have hs (m : ℕ) (hm : m ≤ n) (y : V) :
      ∀ z ∈ (Journal.countdown f m hm y).events, charge z.1 z.2 ≤ 2^k := by
    induction m generalizing y with
    | zero => simp only [Journal.countdown,Journal.events,List.not_mem_nil,false_implies,implies_true]
    | succ m ih =>
      intro z hz
      rw [Journal.countdown,ev_delay,events_bind,List.mem_append] at hz
      exact hz.elim (hb ⟨m,hm⟩ y z) (ih _ _ z)
  intro e he
  unfold ev at he
  rw [observe,ev_delay,Journal.fold,events_bind,List.mem_append] at he
  exact he.elim (ha e) (hs n le_rfl _ e)

theorem sigma (h : ∀ i : Fin n, OK k a (.prod x (.nat i.val))) :
    OK k (.fold n (.atom .kzero)
      (.seq (.pair (.seq (.pair (.atom .fst) (.seq (.atom .snd) (.atom .fst))) a)
        (.seq (.atom .snd) (.atom .snd))) (.atom .kadd))) x := by
  apply fold_all
  · exact free rfl
  intro i y
  apply seq
  · apply pair
    · apply pipe (.prod x (.nat i.val))
      · rfl
      · rw [out_pair,out_seq,out_atom,out_atom,out_atom]
        rfl
      · exact h i
    · exact free rfl
  · exact free rfl

theorem times_right (ha : OK k a x) (hb : OK k b x) (hx : Small k (out b x)) :
    OK k (.seq (.pair a b) (.atom .kmul)) x := by
  apply seq (pair ha hb)
  rw [out_pair]
  apply atom
  rw [charge]
  exact min_le_of_right_le hx

end WLMI.PivotBits.TraceCheck
