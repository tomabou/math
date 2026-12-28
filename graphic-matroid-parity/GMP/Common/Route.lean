import GMP.Panels.GlyphHigher

/-!
# Following a single original name

A replacement edge whose second endpoint has a prescribed name
can be followed using only the tips that transferred that name.
This refines ordinary monotonicity along an edge.
-/

namespace GMP.Panels.Charted

open GMP.Graphic GMP.Search UMP.HI UMP.HI.Config Finset

variable {V : Type} [DecidableEq V] {c : Config V}
  {s t : State V Bit} {k : ℕ} {d : Step2 V} {b : V} {e : V × V}
  {M : V → V → Bit} {p : V → Physical.Code V} {f : V × V → V} {x y : V}
  {C E : V → Bit}

open scoped Classical


def Tagged (s : State V Bit) (p : V → Physical.Code V) (f : V × V → V) :=
  ∀ (j : V) (P : V → Prop),
    (∀ e ∈ s.dummy, f e = j → ∀ z, P z → Adj s.A e.1 z → P e.2) →
    ∀ x, (p x).2 = some j → P x → ∃ y, (p y).1 = some j ∧ P y

omit [DecidableEq V] in
theorem Tagged.stable (w : Tagged s p f) (mat : t.A = s.A) (set : t.dummy = s.dummy) :
    Tagged t p f := by
  unfold Tagged at w ⊢
  rw [mat,set]
  exact w

variable (ins : Physical.Insertion c s t d b)
  (chart : Physical.Chart c M s p)
  (dummy : t.dummy = Insert.insert (d.tip,d.bud) s.dummy)
  (tips : TipPaths s)

def retag (d : Step2 V) (f : V × V → V) (z : V) :=
  Function.update f (d.tip,d.bud) z

include ins dummy

theorem up_new {P : V → Prop} {j : V}
    (close : ∀ e ∈ t.dummy, retag d f j e = j → ∀ z, P z → Adj t.A e.1 z → P e.2)
    (px : P x) (inside : d.inside x = true) (hit : Adj s.A x d.c) : P d.bud := by
  have m : (d.tip,d.bud) ∈ t.dummy := dummy ▸ mem_insert_self ..
  apply close _ m (by simp [retag]) x px
  rw [ins.matrix]
  exact (ins.ok.tip (ins.ok.old_of_adj hit)).mpr ⟨inside,hit.symm⟩

include tips

theorem up_old {P : V → Prop} {j z : V}
    (close : ∀ e ∈ t.dummy, retag d f z e = j → ∀ u, P u → Adj t.A e.1 u → P e.2)
    (e) (me : e ∈ s.dummy) (tag : f e = j) (u) (pu : P u) (hit : Adj s.A e.1 u) :
    P e.2 := by
  have m : e ∈ t.dummy := dummy ▸ mem_insert_of_mem me
  have ne : e ≠ (d.tip,d.bud) := by
    rintro rfl
    exact (ins.fresh _ (tips _ me).1).2 rfl
  apply close e m ((Function.update_of_ne ne _ _).trans tag) u pu
  rw [ins.matrix]
  exact (ins.ok.unchanged (ins.fresh _ (tips e me).1)
    (fun y n => ins.whole _ _ ((tips e me).2.1 y n))).mpr hit

end GMP.Panels.Charted
