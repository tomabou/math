import Rank2.Internal.Closure

/-! Alignment of two regular points by single-coordinate updates.
All tree constraints pertain to the zero point only. The other point
must preserve the nonzero scalar, imposing two short extra conditions. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal
open Pencil Transfer
open Polynomial

variable {m n : ℕ} {K : Type} [Field K]

theorem Guard.translate {f : K → Prop} (h : Guard f n) (a : K) :
    Guard (fun x => f (x-a)) n := by
  obtain ⟨p,hp,hn,he⟩ := h
  refine ⟨p.comp (X-C a),?_,?_,?_⟩
  · rw [natDegree_comp,natDegree_X_sub_C,mul_one]
    exact hp
  · intro e
    have hh := congrArg (fun q : K[X] => q.comp (X+C a)) e
    rw [comp_assoc,sub_comp,X_comp,C_comp,add_sub_cancel_right,comp_X,zero_comp] at hh
    exact hn hh
  · intro x hx
    rw [eval_comp,eval_sub,eval_X,eval_C] at hx
    exact he _ hx

theorem moveL_compose (B S W : Mid m K) (a : Left m K) :
    moveL (advance B S) W (moveL B S a) =
      moveL B (S + (W + S*B*W + W*B*S + S*B*W*B*S)) a := by
  simp only [advance,moveL,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
  abel

namespace Bridge
open Forest (Tree)

variable {d : ℕ} {s : Support m} {T : Tree s} {r i j : Fin m} {x : K}
    {a : Left m K} {b : Right m K} {B S W : Mid m K} {u v : Fin m → K}

theorem update_supported (h : Supported s u) (hr : s r = true) (x : K) :
    Supported s (Function.update u r x) := by
  rw [← spike_update]
  exact h.add (spike_supported hr _)

theorem update_resolves (h : Resolves B (scales u) S)
    (hw : Resolves (advance B S) (scales (spike r (x-u r))) W) :
    Resolves B (scales (Function.update u r x))
      (S + (W + S*B*W + W*B*S + S*B*W*B*S)) := by
  rw [← spike_update,scales_add]; exact h.compose hw

theorem Good.after (h : Good T a B b S)
    (hs : Safe T (advance (advance B S) W) (moveR (advance B S) W (moveR B S b)))
    (hz : moveL B S a * W * moveR B S b = 0)
    (hf : T.Fits (moveL (advance B S) W (moveL B S a))
      (advance (advance B S) W) (moveR (advance B S) W (moveR B S b))) :
    Good T a B b (S + (W + S*B*W + W*B*S + S*B*W*B*S)) := by
  rw [advance_compose,moveR_compose] at hs
  rw [moveL_compose,advance_compose,moveR_compose] at hf
  exact ⟨hs,by rw [move_transfer,h.out,hz,add_zero],hf⟩

structure Duel (T : Tree s) (a : Left m K) (B : Mid m K) (b : Right m K)
    (u v : Fin m → K) (S : Mid m K) : Prop where
  zeroOn : Supported s u
  upperOn : Supported s v
  regular : Resolves B (scales u) S
  lower : Good T a B b S
  upper : Witness a B b v

theorem Duel.ne (h : Duel T a B b u v S) : u ≠ v := by
  intro e
  have he := h.upper.2
  rw [← e,h.regular.res_eq] at he
  exact he h.lower.out

theorem Duel.start (h : Safe T B b) (hw : Witness (T.predicted B b) B b v)
    (hv : Supported s v) : Duel T (T.predicted B b) B b 0 v 0 :=
  ⟨fun _ _ => rfl,hv,by rw [scale_zero]; exact Transfer.zero _,Good.origin h,hw⟩

theorem Duel.guard (h : Duel T a B b u v S) (r : Fin m) :
    Guard (fun x => Domain T (advance B S) (moveR B S b) r (x-u r) ∧
      Witness a B b (Function.update v r x)) (7+30*m) := by
  have hh := ((safe_guard h.lower.safe r).translate (u r)).band (witness_guard h.upper r)
  exact (hh.imp (fun _ hx => ⟨hx.1.1,hx.2⟩)).mono (by omega)

theorem Duel.after (h : Duel T a B b u v S) (hr : s r = true)
    (hw : Resolves (advance B S) (scales (spike r (x-u r))) W)
    (hs : Safe T (advance (advance B S) W) (moveR (advance B S) W (moveR B S b)))
    (hu : Witness a B b (Function.update v r x))
    (hz : moveL B S a * W * moveR B S b = 0)
    (hf : T.Fits (moveL (advance B S) W (moveL B S a))
      (advance (advance B S) W) (moveR (advance B S) W (moveR B S b))) :
    Duel T a B b (Function.update u r x) (Function.update v r x)
      (S + (W + S*B*W + W*B*S + S*B*W*B*S)) :=
  ⟨update_supported h.zeroOn hr x,update_supported h.upperOn hr x,update_resolves h.regular hw,
    h.lower.after hs hz hf,hu⟩

theorem Duel.advance_or_obstruction (h : Duel T a B b u v S) (hr : s r = true)
    (hx : Domain T (advance B S) (moveR B S b) r (x-u r))
    (hu : Witness a B b (Function.update v r x)) :
    (∃ D, Duel T a B b (Function.update u r x) (Function.update v r x) D) ∨
      ∃ i j, s i = true ∧ s j = true ∧
        ¬ Vanishes (T.predicted (advance B S) (moveR B S b))
          (advance B S) (moveR B S b) (trio r i j) 0 := by
  let G := advance B S
  let W := step G r (x-u r)
  have hw : Resolves G (scales (spike r (x-u r))) W := of_regular hx.1
  by_cases hz : moveL B S a * W * moveR B S b = 0
  · by_cases hf : T.Fits (moveL G W (moveL B S a)) (advance G W) (moveR G W (moveR B S b))
    · exact Or.inl ⟨_,h.after hr hw hx.2 hu hz hf⟩
    · exact Or.inr (obstruction h.lower.safe h.lower.fits hr hw (.inr hf) 0)
  · exact Or.inr (obstruction h.lower.safe h.lower.fits hr hw (.inl hz) 0)

end Bridge
end Rank2.Internal
