import Rank2.Internal.Color

/-! Creating a prescribed color at a new endpoint. The site moved
is determined before choosing its value. Any nonzero admissible
parameter works, provided the selected endpoints stay live. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star

variable {m : ℕ} {K : Type} [Field K] {i j k r t : Fin m} {W Z : Cells m K}
    {x a b c : K} {M N D E : Mat2 K} {V : Set (Fin m)} {u v : Bool}

set_option maxHeartbeats 800000 in
theorem Color.create (hc : Color W u i j) (hp : Proper (W i j) (W j i))
    (hi : ¬Color W u i t) (hj : ¬Color W u j t) (hd : ¬Identical W i j t)
    (hx : x ≠ 0) (he : Step W Z j x i t) (hf : Step W Z j x t i) :
    Color Z u i t := by
  by_contra hz
  apply hd
  cases u
  · obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hp.blue hc
    have hab : b ≠ a := by
      intro h
      apply hc
      rw [ha,hb,h,adj_scalar]
    have hu := no_blue hi
    have hv := no_blue hj
    have hw := no_blue hz
    unfold Step at he hf
    rw [hb] at hf
    rw [ha,show W i t = (W t i).adjugate by rw [hu,adj_adj],
      show W j t = (W t j).adjugate by rw [hv,adj_adj],
      show Z i t = (Z t i).adjugate by rw [hw,adj_adj]] at he
    have hl := blue_push (M := W t j) (N := W t i) (E := Z t i) hab hx hf he
    exact ⟨by rw [← adj_adj (W i t),← hu,hl,hv,adj_adj],hl⟩
  · have hm := hc.nonscalar hp
    have hn := hc.rev.nonscalar hp.reverse
    exact ⟨red_push hm (no_red hi).1 (no_red hj).1 (no_red hz).1 he hx,
      red_push_rev hn (no_red hi).2 (no_red hj).2 (no_red hz).2 hf hx⟩

omit [Field K] in
theorem Identical.symm (h : Identical W i j t) : Identical W j i t := ⟨h.1.symm,h.2.symm⟩
omit [Field K] in
theorem Identical.trans (h : Identical W i j t) (g : Identical W j r t) : Identical W i r t :=
  ⟨h.1.trans g.1,h.2.trans g.2⟩
omit [Field K] in
theorem identical_refl (W : Cells m K) (i t : Fin m) : Identical W i i t := ⟨rfl,rfl⟩

theorem Color.ne_of (h : Color W u i t) (g : ¬Color W u j t) : ¬ Identical W i j t :=
  fun e => g (h.left e)

def Wedge (W : Cells m K) (u : Bool) (i j t : Fin m) :=
  Color W u i j ∧ Color W (!u) i t ∧ ¬ Color W u j t ∧ ¬ Identical W i j t

theorem Wedge.push (h : Wedge W u i j t) (hp : Proper (W i j) (W j i))
    (hp' : Proper (W i t) (W t i)) (hx : x ≠ 0)
    (he : Step W Z j x i t) (hf : Step W Z j x t i)
    (hc : Color Z (!u) i t) : ¬ Proper (Z i t) (Z t i) := by
  have hn : ¬Color W u i t := by simpa using h.2.1.excludes hp'
  exact fun hz => (h.1.create hp hn h.2.2.1 h.2.2.2 hx he hf).excludes hz hc

end Rank2.Internal.Star
