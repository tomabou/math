import FastLDMI.Clip.Branch

/-! # The branch construction and its downward certificate -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Clip.Renewal
open Polar Arbor
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {P Q : Input V K} {C : V → Prop} {h k : V} {e : U → V}
  {L M O N : Matrix V V K} {D : Finset V} {x : Bed V K} {y : Store V K}
  {l : ℤ} {q r : V → ℤ} {f g : V → K}

def Valid (Q : Input V K) (C : V → Prop) (k : V) (N M : Matrix V V K)
    (y : Store V K) (r : V → ℤ) (e : U → V) :=
  Forest Q C y N ∧ (Q.tile e y.q M).Ordinary ∧ ∀ j, e j = k → (Q.tile e r M).Good j

variable (a : Switch P Q D) (b : Branch P C h q L l f x O)
  (t : Renewal P C D h k l L N M y.q r g)
  (c : Stamp P Q C D x.q y.q O N (Forest Q C y N))
include a b t c

theorem partialStep (s : Span C e) (z : (P.reserve e q L).Attains (partOf e D)) :
    ∃ R, Table.Up (P.reserve e q L) (Q.reserve e r M) (partOf e D) R
      (Valid Q C k N M y r e) := by
  obtain ⟨i,u⟩ := s.fill _ b.center
  obtain ⟨j,v⟩ := s.fill _ t.center
  obtain ⟨R,w⟩ := c.step s (b.descend s a.old z)
  have d (i : V) (m : C i) : Q.mate i ≠ i := by rw [a.mate]; exact b.ordinary _ m
  rw [Input.reserve_eq s b.ordinary,Input.reserve_eq s d] at w
  have m := w.before (b.row s u).compatible.preserves
  rw [b.lower s u] at m
  obtain ⟨z',d',o,n,p,e'⟩ := t.read s i j u v
  have hh := (b.attains s u z).clipped m (screen_projects _ _) rfl (b.face.unit s)
    (skew_sub a.old _) o n p
  dsimp only at hh
  rw [show (Q.tile e y.q N).q = y.q ∘ e from rfl,← e',b.rise s u,Q.update e y.q N (t.map s j v),t.rise Q s v] at hh
  rw [Input.reserve_eq s b.ordinary,Input.reserve_eq s d]
  refine ⟨_,hh.map fun k => ⟨k.1,k.2.1,fun j' z' => ?_⟩⟩
  rw [s.inj (z'.trans v.symm)]
  exact k.2.2

theorem stamp (m : ∀ i j, C i → C j → (y.m i = y.m j ↔ x.m i = x.m j)) :
    Stamp P Q C D q r L M (Real Q C k r M (.fork l g y.toBed y.nodes)) := by
  refine ⟨t.parity b c,t.unit b c,?_⟩
  intro U _ _ e s z
  obtain ⟨R,w⟩ := t.partialStep a b c s z
  refine ⟨R,w.rel,w.approx,fun p => ?_⟩
  have old := b.face.reserve_safe s a.old
  have low := (w.finish p).1
  have each {W : Type} [Fintype W] [DecidableEq W] {d : W → V} (u : Span C d) :
      Valid Q C k N M y r d := by
    have v := b.face.reserve_safe u a.old
    obtain ⟨S,j⟩ := t.partialStep a b c u (across u s v z)
    exact discharge u s v old j w p
  refine .fork ⟨low.toSurface,b.positive,t.center,?_,?_,?_,t.ready b,t.prices,t.map,
    fun {_} _ _ {_} z => (each z).2.1,fun {_} _ _ {_} z => (each z).2.2⟩ low.stored
  · obtain ⟨i,u,v⟩ := b.split
    by_cases n : x.m i = x.m k
    · exact ⟨h,b.center,fun e => v (n.trans ((m _ _ b.center t.center).mp e).symm)⟩
    exact ⟨i,u,fun e => n ((m _ _ u t.center).mp e)⟩
  · rw [a.mate]; exact b.ordinary
  intro i u
  rw [c.parity _ t.center,c.parity _ u,← b.parity _ t.center,b.parity _ u]

end
end FastLDMI.Clip.Renewal
