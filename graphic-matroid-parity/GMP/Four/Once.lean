import GMP.Four.Motion

/-!
# One repair for a row

One comparison of bits selects the new pairing. The mathematical
proof of its persistence is independent of how many updates occur
between the repair and a later inquiry.
-/

namespace GMP.Four

variable {V E U Y C : Type} {x z r s t : E} {u v w : V} {Q : V → Prop}
  {A B D : U} {y j : Y} {p p' : Pattern} {i d k h : ℕ} {c : C} {b : Option C}

namespace Scene

variable {m : Scene V E U Y C}

variable {f g : V → Bool} {E' U' Y' C' : Type} {m' : Scene V E' U' Y' C'} {y' : Y'}

def change (a c : Bool) := if a = c then Pattern.across else Pattern.reverse
def fix (q : Quad V) (g : V → Bool) := change (g q.a) (g q.c)

theorem pick_split {q : Quad V} (bad : q.Both f) (s : q.Split f p) :
    fix q f = p := by
  have a : f q.a ≠ f q.b := bad false
  have c : f q.c ≠ f q.d := bad true
  have e := s.equal false
  unfold fix change
  cases p
  · exact (a e).elim
  · exact ite_eq_left (show f q.a = f q.c from e)
  · have ne : f q.a ≠ f q.c := fun k => c (k.symm.trans e)
    exact ite_eq_right ne

theorem Sound.correct (h : m.Sound) (x : m.Excludes y f) (bad : (m.row y).Both f) :
    ∃ d, m.Seal y d (fix (m.row y) f) := by
  obtain ⟨d,p,s,t⟩ := repair h x bad
  exact ⟨d,by rw [pick_split bad s]; exact t⟩

theorem once (h : m.Sound) (x : m.Excludes y f) (bad : (m.row y).Both f)
    (initial : m.PairRow y d) (motion : m.Moves y m' y' d) (later : m'.Excludes y' g) :
    ¬ (m'.aux y' (fix (m.row y) f)).Both g := by
  obtain ⟨i,chosen⟩ := h.correct x bad
  have e : m.PairRow y d → i = d := by
    intro old
    have n : ¬ m.Permitted y .base := forbidden x bad
    obtain ⟨A,t,u⟩ := chosen.anchor.witness
    have split : m.Early y i (fix (m.row y) f) :=
      ⟨chosen.quiet,A,t,(u false).varies,fun j k => k (chosen.preserved _ t.le u.even j)⟩
    exact old.same_level n split
  have id := e initial
  subst d
  exact later (chosen.move motion).valid

end Scene
end GMP.Four
