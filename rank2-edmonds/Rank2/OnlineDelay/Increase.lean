import Rank2.OnlineDelay.Contract

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineDelay
open Online
open Forest Meso Meso.Delay OnlineRect Internal Polynomial Run Forest.Circuit
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


variable {p h v u : ℕ} [Field K] [DecidableEq K] {g : Gauge K}
    {L : Matrix (Fin n) (Line m) K} {M : Mid m K} {R : EntryTable m p K}
    {D E ε : ℝ} {P Q : ℕ[X]} {q : Handler m n p a} {A : Held m n p a K}

theorem increase (hc : c ≤ k) (hd : D ≤ E) (hp : ∀ i, P.eval i ≤ Q.eval i)
    (h₁ : Serves q g h (P.eval (h+H+m)) c b d w D ε P H A L M R) :
    Serves q g h (Q.eval (h+H+m)) k b d w E ε Q H A L M R := by
  have hs (s : ℕ) : getW c d w s ≤ getW k d w s := by unfold getW;gcongr
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x y z hx hy hz
    have he := (h₁.depot x y z hx hy hz).weaken (Nat.mul_le_mul_right _ hc) (hp _)
    exact ⟨he.center,he.base,he.measured,fun B => (he.get B).weaken (hs _) le_rfl⟩
  · intro I _ _ e he
    exact (h₁.left I e he).weaken (hs _) (hp _)
  · intro I _ _ e he
    exact (h₁.core I e he).weaken (hs _) (hp _)
  · intro I _ _ e he
    exact (h₁.right I e he).weaken (hs _) (hp _)
  · intro s I J _ _ _ _ e f h₀ hi hj
    exact (h₁.part s I J e f h₀ hi hj).weaken (by unfold partW;gcongr) (hp _)
  · intro s σ x y S hx hy hxy ht
    obtain ⟨f,F,hf,hw,ha,hl⟩ := h₁.shift s σ x y S hx hy hxy ht
    exact ⟨f,F,hf,hw.weaken (Nat.add_le_add (hs _) (by gcongr)) (hp _),ha,
      fun _ hm hx hy => (hl _ hm hx hy).mono (hp _)⟩

theorem correct_more {f : Service} (h : Correct f ε c D P)
    (hc : c ≤ k) (hd : D ≤ E) (hp : ∀ i, P.eval i ≤ Q.eval i) : Correct f ε k E Q := by
  refine ⟨h.lower.trans hc,h.pos.trans_le hd,?_,?_⟩
  · intro q m n p b d w H hr ho a ha K _ _ g t A L M R hb hm
    exact increase hc hd hp
      (h.access q m n p b d w H hr ho a ha K g t A L M R hb hm)
  · intro q m n p b w H hn he hb hs hi s h₁ a ha K _ _ g t A L M R hA
    exact (h.materialize q m n p b w H hn he hb hs hi s h₁ a ha K g t A L M R hA).weaken
      (by unfold applyW;gcongr) (hp _)

theorem charges_more (h : Charges ε c D P)
    (hc : c ≤ k) (hd : D ≤ E) (hp : ∀ i, P.eval i ≤ Q.eval i) : Charges ε k E Q := by
  refine ⟨h.lower.trans hc,h.pos.trans_le hd,?_,?_⟩
  · intro m n p b d w H hr a ha
    obtain ⟨q,hq⟩ := h.access m n p b d w H hr a ha
    exact ⟨q,fun K _ _ g t A L M R hb hm =>
      increase hc hd hp (hq K g t A L M R hb hm)⟩
  · intro m n p b w H hn he hb hs hi s h₁ a ha
    obtain ⟨q,hq⟩ := h.materialize m n p b w H hn he hb hs hi s h₁ a ha
    refine ⟨q,?_⟩
    intro K _ _ g t A L M R hA
    exact (hq K g t A L M R hA).weaken (by unfold applyW;gcongr) (hp _)

end Rank2.OnlineDelay

