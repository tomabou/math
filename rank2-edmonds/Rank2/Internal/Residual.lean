import Rank2.Internal.Weights

/-! The next prediction is evaluated at the residual displacement to the
*old* witness. Its state vector only has six possibly nonzero coordinates.
The tree paths in the predicted row therefore cost linear total degree. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Bridge
open Pencil Transfer
open Forest (Tree)
open Polynomial

variable {m : ℕ} {K : Type} [Field K] {s : Support m} {T : Tree s}
    {r i j : Fin m} {x : K} {b : Right m K} {B S W : Mid m K} {u : Fin m → K}

theorem from_right {X : Mid m K} (h : Resolves B X S) (b : Right m K) :
    S*b = X*moveR B S b := by
  rw [moveR,Matrix.mul_add,← Matrix.mul_assoc X,← Matrix.mul_assoc X,
    ← Matrix.add_mul,h.left]

theorem residual_regular (h : regular B (scales u)) {v : Fin m → K}
    (hr : Resolves B (scales v) S) : regular (advance B S) (scales (u-v)) :=
  after_regular hr (by rw [← scales_add,add_sub_cancel]; exact h)

theorem residual_state {v : Fin m → K}
    (hr : Resolves B (scales v) S) (hw : Resolves (advance B S) (scales (u-v)) W)
    (b : Right m K) : W*moveR B S b = scales (u-v)*moveR B (res B (scales u)) b := by
  have he := (hr.compose hw).res_eq
  rw [← scales_add,add_sub_cancel] at he
  rw [from_right hw,moveR_compose,he]

def residualValue (T : Tree s) (B : Mid m K) (b : Right m K)
    (r : Fin m) (u : Fin m → K) (x : K) : K :=
  (prediction T B b r x * (scales (u - spike r x) * moveR B (res B (scales u)) b)) () ()

theorem residual_zero (h : Witness (T.predicted B b) B b u) (r : Fin m) :
    residualValue T B b r u 0 ≠ 0 := by
  intro e
  rw [residualValue,prediction_zero,spike_zero,sub_zero,← from_right (of_regular h.1),
    ← Matrix.mul_assoc] at e
  apply h.2
  ext i j
  cases i; cases j; exact e

theorem residual_test (h : regular B (scales u)) (hr : regular B (scales (spike r x)))
    (hn : residualValue T B b r u x ≠ 0) :
    Witness (prediction T B b r x) (moved B r x) (rhs B b r x) (u - spike r x) := by
  have he := of_regular hr
  have hw := residual_regular h he
  refine ⟨hw,fun e => hn ?_⟩
  rw [residualValue,← residual_state he (of_regular hw),← Matrix.mul_assoc]
  exact congrFun (congrFun e ()) ()

def trioLines (r i j : Fin m) : Finset (Line m) :=
  ({r,i,j} : Finset (Fin m)) ×ˢ Finset.univ

theorem trioLines_card (r i j : Fin m) : (trioLines r i j).card ≤ 6 := by
  rw [trioLines,Finset.card_product,Finset.card_univ,Fintype.card_fin]
  have h := Finset.card_insert_le r ({i,j} : Finset (Fin m))
  have d := Finset.card_insert_le i ({j} : Finset (Fin m))
  rw [Finset.card_singleton] at d
  omega

theorem sum_short (hu : Supported (trio r i j) u) (a : Left m K) (w : Right m K) :
    (a*(scales u*w)) () () =
      ∑ q ∈ trioLines r i j, a () q * (u q.1 * w q ()) := by
  rw [Matrix.mul_apply]
  simp only [scales,Matrix.diagonal_mul]
  apply (Finset.sum_subset (Finset.subset_univ _) _).symm
  intro q _ hq
  have he : trio r i j q.1 = false := by simpa [trio,trioLines] using hq
  rw [hu _ he,zero_mul,mul_zero]

theorem residual_degree (hu : Supported (trio r i j) u)
    (T : Tree s) (B : Mid m K) (b : Right m K) :
    QuotientOn (Domain T B b r) (6*(9*m+4)) (residualValue T B b r u) := by
  let w := moveR B (res B (scales u)) b
  let f := fun q : Line m => fun x =>
    prediction T B b r x () q * ((u-spike r x) q.1 * w q ())
  have hq (q : Line m) : QuotientOn (Domain T B b r) 1 (fun x => (u-spike r x) q.1) := by
    by_cases e : q.1 = r
    · simpa only [Pi.sub_apply,spike_apply,e,ite_true,sub_eq_add_neg,id_eq] using
        (QuotientOn.const (D := Domain T B b r) (n := 0) (u r)).add QuotientOn.identity.neg
    · simp only [Pi.sub_apply,spike_apply,e,ite_false]
      exact QuotientOn.const _
  have hg := QuotientOn.sum (u := f) (trioLines r i j) (n := 9*m+4)
    (D := Domain T B b r) (fun q _ =>
      (prediction_degree T B b r q).mul ((hq q).mul (QuotientOn.const (n := 0) _)))
  refine (hg.mono (Nat.mul_le_mul_right _ (trioLines_card ..))).congr ?_
  intro x _
  exact (sum_short (supported_sub hu (spike_supported (trio_one ..) x)) _ _).symm

theorem residual_guard (h : Safe T B b) (hw : Witness (T.predicted B b) B b u)
    (hu : Supported (trio r i j) u) :
    ∃ p : K[X], p.natDegree ≤ 6*(9*m+4) ∧ eval 0 p ≠ 0 ∧
      ∀ x, Domain T B b r x → eval x p ≠ 0 →
        Witness (prediction T B b r x) (moved B r x) (rhs B b r x) (u - spike r x) := by
  obtain ⟨p,hp,h₀,he⟩ := (residual_degree hu T B b).avoid (domain_zero h r) (residual_zero hw r)
  exact ⟨p,hp,h₀,fun x hx hd => residual_test hw.1 hx.1 (he _ hx hd)⟩

end Rank2.Internal.Bridge
