import GMP.Four.Clean

/-!
# Two touched edges on distinct auxiliary paths

The sum of the two edge cuts crosses both paths. Its first
distinction is the one already identified for the four ends.
-/

namespace GMP.Four

variable {V E U Y C : Type} {x z r s t : E} {u v w : V} {Q : V → Prop}
  {A B D : U} {y j : Y} {p p' : Pattern} {i d k h : ℕ} {c : C} {b : Option C}

namespace Scene

variable {m : Scene V E U Y C}

theorem delta_swap (m : Scene V E U Y C) (d : ℕ) (x z : E) :
    m.delta d x z = m.delta d z x := by
  funext A
  exact propext (and_congr_right fun _ => ne_comm)

theorem First.symm (a : m.First d x z) : m.First d z x :=
  ⟨Same.symm a.prior,by rw [delta_swap]; exact a.apart⟩

theorem separate_legs (f : m.Two y x z) (n : ¬ m.Connected y p x z) :
    (m.aux y p).Both ((Support.pair x z).bit m.T) := by
  intro i
  have t := (Quad.perm_touch _ p _).mpr f.tx
  have r := (Quad.perm_touch _ p _).mpr f.tz
  have left : ¬ ((m.aux y p).hit i (m.T.side x) ↔ (m.aux y p).hit i (m.T.side z)) := by
    intro eq
    by_cases e : (m.aux y p).hit i (m.T.side x)
    · exact n ⟨i,e,eq.mp e⟩
    have z' := mt eq.mpr e
    have a : (m.aux y p).hit (!i) (m.T.side x) := by
      by_contra k
      exact (Quad.touch_at _ i _).mp t (iff_of_false e k)
    have b : (m.aux y p).hit (!i) (m.T.side z) := by
      by_contra k
      exact (Quad.touch_at _ i _).mp r (iff_of_false z' k)
    exact n ⟨_,a,b⟩
  intro eq
  apply left
  unfold Quad.hit Path
  exact not_congr (xor_both eq)

theorem different (h : m.Sound) (prev : m.Below (m.low.level y)) (a : m.Permitted y p)
    (f : m.Two y x z) (n : ¬ m.Connected y p x z) :
    ∃ d < m.low.level y, m.First d x z ∧ m.cuts.name d (m.delta d x z) = m.low.color y := by
  have g := separate_legs f n
  by_cases tr : m.Trivial y
  · rw [tr.original a] at g
    exact (tr.none _ g).elim
  rcases a with ⟨_,t⟩|⟨d,lt,s⟩
  · contradiction
  have free (u) (e : u ∈ Support.pair x z) : m.Free (d+1) u := by
    change u = x ∨ u = z at e
    rcases e with rfl|rfl
    · exact f.fx.le lt
    · exact f.fz.le lt
  obtain ⟨r,t,pair,first,val⟩ := free_pair (F := .pair x z) h (prev.le lt.le) s
    (tint h prev s tr) free g
  rcases pair.orient with eq|eq
  · cases eq; exact ⟨d,lt,first,val⟩
  · cases eq
    exact ⟨d,lt,first.symm,by rw [delta_swap]; exact val⟩

theorem located (h : m.Sound) (prev : m.Below (m.low.level y)) (a : m.Permitted y p) :
    m.Located y p := by
  constructor
  · intro x z f eq
    by_contra n
    obtain ⟨_,lt,first,_⟩ := different h prev a f n
    exact first.visible lt (allows _) eq
  · intro x z f d lt first
    by_cases c : m.Connected y p x z
    · exact connected_color h prev a f c lt first
    obtain ⟨_,_,p',eq⟩ := different h prev a f c
    rw [first.unique p']
    exact eq

end Scene
end GMP.Four
