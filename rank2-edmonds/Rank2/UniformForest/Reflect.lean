import Rank2.UniformForest.Trace

/-! Recover the exact postcondition of the actual labelled response
from a universally quantified continuation specification. Both the
success tag and the full payload are observable in a single test. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open Forest Run
universe u v
variable {K : Type} [Field K] [DecidableEq K] {h : K → ℕ} {g : Gauge K}
    {A B C D : Wire} {I : Type u} {J : Type v} {V : I → Wire} {W : J → Wire}
    {i : I} {a : A K} {y : V i K}
    {w w' t t' b b' c c' N : ℕ} {p : Flow A V} {q : ∀ i, Flow (V i) W}


namespace Trace

theorem cannot_fail {P : ∀ i, V i K → ℕ → Prop}
    (hp : Trace (height g) p a w b .fail) (hf : Flows g p a P t) : False := by
  obtain ⟨j,z,s,_,hs⟩ := hf UnitW Flag (.flag false) (fun _ => .flag true) ()
  have hx := hs.val
  rw [hp] at hx
  exact Bool.false_ne_true hx

/-- The fallback receives a value of exactly the requested type, so
the test does not need to manufacture an arbitrary element of a wire. -/
private def test [DecidableEq I] (V : I → Wire) (i j : I) :
    Code (Both (V i) (V j)) (Both Flag (V i)) :=
  if h : j = i then .pair (.flag true) (h ▸ (Code.snd (A := V i) (B := V j)))
  else .pair (.flag false) .fst

theorem reflects {P : ∀ i, V i K → ℕ → Prop}
    (hp : Trace (height g) p a w b (.send i y)) (hf : Flows g p a P t) :
    ∃ u, P i y u ∧ w ≤ u ∧ b ≤ t := by
  classical
  obtain ⟨j,z,s,hz,hs'⟩ := hf (V i) (Both Flag (V i)) (.pair (.flag false) .arg)
    (test V i) y
  have hs := And.intro hs'.val (And.intro hs'.work hs'.peak)
  rw [hp] at hs
  dsimp only [Outcome.follow] at hs
  have hj : j = i := by
    by_contra hne
    simp only [test,hne,↓reduceDIte] at hs
    exact Bool.false_ne_true (congrArg Prod.fst hs.1.symm)
  subst j
  simp only [test,↓reduceDIte,prefixCost,Code.run,step,Run.pure,Run.bind,
    add_zero,Nat.max_zero,Prod.mk.injEq,true_and] at hs
  obtain ⟨rfl,hw,hb⟩ := hs
  exact ⟨s,hz,by omega,hb⟩

theorem arrives {P : ∀ i, V i K → Prop}
    (hp : Trace (height g) p a w b (.send i y)) (hf : Arrives g p a P t c) :
    P i y ∧ w ≤ t ∧ b ≤ c := by
  obtain ⟨u,⟨hy,hu⟩,hw,hb⟩ := hp.reflects hf
  exact ⟨hy,hw.trans hu,hb⟩

end Trace
end Rank2.UniformForest
