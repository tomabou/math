import GMP.Panels.GlyphWoods

namespace GMP.Panels.Charted

open GMP.Graphic GMP.Search UMP.HI UMP.HI.Config Finset

variable {V : Type} [DecidableEq V] {c : Config V}
  {s t : State V Bit} {k : ℕ} {d : Step2 V} {b : V} {e : V × V}
  {M : V → V → Bit} {p : V → Physical.Code V} {f : V × V → V} {x y : V}
  {C E : V → Bit}

open scoped Classical


def Ascends (s : State V Bit) (p : V → Physical.Code V) :=
  ∀ L : V → ℕ, (∀ e ∈ s.dummy, ∀ x, Adj s.A e.1 x → L x ≤ L e.2) →
    ∀ x i, (p x).2 = some i → ∃ y, (p y).1 = some i ∧ L x ≤ L y

omit [DecidableEq V] in
theorem Ascends.stable (w : Ascends s p) (mat : t.A = s.A) (set : t.dummy = s.dummy) :
    Ascends t p := by
  unfold Ascends at w ⊢
  rw [mat,set]
  exact w

variable (ins : Physical.Insertion c s t d b)
  (chart : Physical.Chart c M s p)
  (dummy : t.dummy = Insert.insert (d.tip,d.bud) s.dummy)
  (tips : TipPaths s)
  (L : V → ℕ) (mono : ∀ e ∈ t.dummy, ∀ x, Adj t.A e.1 x → L x ≤ L e.2)

include ins dummy mono

theorem step_up (inside : d.inside x = true) (hit : Adj s.A x d.c) :
    L x ≤ L d.bud := by
  have m : (d.tip,d.bud) ∈ t.dummy := dummy ▸ mem_insert_self ..
  apply mono _ m x
  rw [ins.matrix]
  exact (ins.ok.tip (ins.ok.old_of_adj hit)).mpr ⟨inside,hit.symm⟩

include tips

theorem previous_steps (e : V × V) (me : e ∈ s.dummy) (x : V) (hit : Adj s.A e.1 x) :
    L x ≤ L e.2 := by
  have m : e ∈ t.dummy := dummy ▸ mem_insert_of_mem me
  apply mono _ m x
  rw [ins.matrix]
  exact (ins.ok.unchanged (ins.fresh _ (tips e me).1)
    (fun z hit => ins.whole _ _ ((tips e me).2.1 z hit))).mpr hit

end GMP.Panels.Charted
