import Rank2.Internal.CrownFault

/-! On a prime star the initial panel and the final panel run on
the same data. The longer transport loop is therefore unnecessary. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Crown
open Set Rank2.Internal.Star
open Cut (CrownReply CrownAnswer)
open Board (Spots)
open Panel (Data data)
variable {m d n h : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {W : Cells m K} {k i j : Fin m} {a : Left m K} {C : Mid m K} {b : Right m K}
    {s : Slots m} {z : Fin d → K} {L : BoolMM.Library d m} {P : Polynomial ℕ}

def guard (m : ℕ) : Code (Spots m) Flag :=
  let eq (i : Fin 4) : Code (Spots m) Flag :=
    .seq (.pair (.atIdx .arg i) (.atIdx .arg 3)) (Bridge.Scene.same m)
  Frag.either (eq 0) (eq 1)

def clip (k : Fin m) : Code (Spots m) (Spots m) :=
  .cond (guard m)
    (Panel.record (.atIdx .arg 0) (.atIdx .arg 1) (.atIdx .arg 2) (.addr k)) .arg

theorem clip_ok (g : Gauge K) (k : Fin m) (s : Slots m) :
    Cost g (clip k) s (trim k s) 107 12 := by
  have h := Cost.arg (A := Spots m) (g := g) (h := 0) (x := s) (fun _ => trivial)
  have e (i : Fin 4) := Tests.equal (h.get i) (h.get 3)
  have a (i : Fin 4) := (h.get i).weaken (W := 16) (by decide) le_rfl
  refine (((e 0).either (e 1)).choose (w' := 72) (h' := 0) ?_ ?_).weaken le_rfl (by decide)
  · intro he
    rw [trim,ite_eq_left he]
    exact Panel.record_ok (a 0) (a 1) (a 2) (at_const ..)
  · intro he
    rw [trim,ite_eq_right he]; exact h.weaken (by decide) le_rfl

def decide (k : Fin m) (L : BoolMM.Library d m) : Code (Panel.Data d m) (CrownReply m) :=
  .cond (.seq (Panel.initial k L) .fst)
    (.pair (.flag true) (.seq (Panel.finish k L) (clip k)))
    (.pair (.flag false) (Panel.record (.addr k) (.addr k) (.addr k) (.addr k)))

def decideW (m n : ℕ) := Panel.initialW m n + (1 + (1 + (Panel.finishW m n + 107)))
def decideH (m h : ℕ) (P : Polynomial ℕ) :=
  max (Panel.peak h) (max 12 (Panel.finishH m h h P))

theorem decide_ok (hi : i ∈ leaves k)
    (hv : Panel.View g h h .arg (data z (leaves k) i (leaf (Rect.normal a C b) k))
      z (leaves k) i (leaf (Rect.normal a C b) k))
    (hl : BoolMM.Correct L n P) (hm : Rich K)
    (h₁ : Local a C b (Support.all m)) (h₂ : Active a b (Support.all m))
    (hc : Strong (Rect.normal a C b) k) :
    Yields g (decide k L) (data z (leaves k) i (leaf (Rect.normal a C b) k))
      (CrownAnswer a C b) (decideW m n) (decideH m h P) := by
  let W := Rect.normal a C b
  let X := data z (leaves k) i (leaf W k)
  obtain ⟨⟨r,u,t⟩,ht,he⟩ := Panel.initial_ok hv (fun _ hi _ hj =>
    (hc.spokes.hub.face hi hj).symm) k hl
  have hb := ht.seq (Cost.fst (B := Flag) (D := Both Flag (Plan.Sites m))
    (g := g) (h := 0) trivial (u,t) (y := r))
  cases r
  · have hq := Panel.record_ok (at_const g (A := Panel.Data d m) X k)
      (at_const g X k) (at_const g X k) (at_const g X k)
    refine ⟨_,(hb.cond (p := .pair (.flag true) (.seq (Panel.finish k L) (clip k)))
      (q := .pair (.flag false) (Panel.record (.addr k) (.addr k) (.addr k) (.addr k)))
      ((Cost.flag g X false).pair hq)).weaken (by unfold decideW; omega)
      (by unfold decideH; omega),.inl ⟨rfl,?_⟩⟩
    exact hc.accepted (h₁.framed h₂) rfl he
  · obtain ⟨s,hs,hf⟩ := Panel.finish_ok hv (fun h => hc.anchor h hi) k hl
    refine ⟨_,(hb.cond (p := .pair (.flag true) (.seq (Panel.finish k L) (clip k)))
      (q := .pair (.flag false) (Panel.record (.addr k) (.addr k) (.addr k) (.addr k)))
      ((Cost.flag g X true).pair (hs.seq (clip_ok g k s)))).weaken (by unfold decideW; omega)
      (by unfold decideH; omega),.inr ⟨rfl,?_⟩⟩
    apply verdict (d := t) hm h₁ h₂ hc _ hf
    cases u
    · exact .inr he
    · exact .inl he

end Rank2.Internal.Crown

