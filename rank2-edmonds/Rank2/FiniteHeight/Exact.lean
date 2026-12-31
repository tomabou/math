import Rank2.CheckRank.Expansion
import Rank2.FiniteHeight.Represent

/-!
# One finite test for a fractional height bound

The test is sound on all assignments. For inputs with zero padding
after coordinate d it is also complete, with no search bound or
auxiliary witness parameter.
-/
set_option autoImplicit false
namespace Rank2.Synth
open FiniteHeight

def finiteProbe (d b : ℕ) (s : Tm) : Fml :=
  let l := terms d b
  CheckRank.disj l fun u => CheckRank.disj l (fractionTest s b u)

variable {K : Type} [Field K] [DecidableEq K] {x : ℕ → K} {b d : ℕ} {s : Tm}

theorem finiteProbe_iff :
    (finiteProbe d b s).holds x ↔
      ∃ u ∈ terms d b, ∃ v ∈ terms d b, (fractionTest s b u v).holds x := by
  simp only [finiteProbe,CheckRank.holds_disj]

theorem finiteProbe_sound (h : (finiteProbe d b s).holds x) : Fraction x b (s.eval x) := by
  obtain ⟨u,_,v,_,hp⟩ := finiteProbe_iff.mp h
  obtain ⟨⟨hu,hv,hw,ht⟩,hne,he⟩ := fractionTest_iff.mp hp
  exact ⟨_,hne,⟨v,hv,ht,rfl⟩,⟨u,hu,hw,he.symm⟩⟩

theorem finiteProbe_complete (hx : ∀ i, d ≤ i → x i = 0)
    (h : Fraction x b (s.eval x)) : (finiteProbe d b s).holds x := by
  obtain ⟨q,hq,hd,hn⟩ := h
  obtain ⟨v,hv,hl,hw,hv'⟩ := FiniteHeight.represent hx hd
  obtain ⟨u,hu,hm,ht,hu'⟩ := FiniteHeight.represent hx hn
  refine finiteProbe_iff.mpr ⟨u,hu,v,hv,fractionTest_iff.mpr ⟨⟨hm,hl,ht,hw⟩,?_,?_⟩⟩
  · rwa [hv']
  · rw [hv',hu']

end Rank2.Synth
