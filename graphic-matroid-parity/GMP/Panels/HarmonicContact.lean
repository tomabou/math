import GMP.Panels.GlyphHigher

namespace GMP.Panels.Harmonic

open GMP.Graphic GMP.Search UMP.HI UMP.HI.Config Finset

variable {V : Type} [DecidableEq V] {c : Config V}
  {s t : State V Bit} {k : ℕ} {d : Step2 V} {b : V} {e : V × V}
  {M : V → V → Bit} {p : V → Physical.Code V} {f : V × V → V} {x y : V}
  {C E : V → Bit}

open scoped Classical

open UMP.HI.Reverse UMP.Frozen


omit [DecidableEq V] in
theorem undirected {base : V → Bool} (h : Bipartite base M) (x y : V) :
    Physical.bit M x y = M x y + M y x := by
  by_cases hit : M x y ≠ 0
  · have z : M y x = 0 := by
      by_contra ne
      exact Bool.noConfusion ((h x y hit).1.symm.trans (h y x ne).2)
    rw [z,add_zero,Pf.nonzero _ hit]
    exact Pf.nonzero _ (Physical.bit_ne.mpr (.inl hit))
  rw [not_not.mp hit,zero_add]
  by_cases e : M y x ≠ 0
  · rw [Pf.nonzero _ e]
    exact Pf.nonzero _ (Physical.bit_ne.mpr (.inr e))
  rw [not_not.mp e]
  exact Physical.zero (fun z => z.elim hit e)

omit [DecidableEq V] in
theorem null {base : V → Bool} (h : Bipartite base M) (x : V) :
    Physical.bit M x x = 0 := Physical.zero (fun e => h.flip e rfl)

theorem unpivot {base : V → Bool} (ok : d.Valid base M)
    (hx : d.old x) (hy : d.old y) :
    M x y = d.after M x y +
      d.after M x d.pivot.col * d.after M d.pivot.row y := by
  have eq := d.copy.restore_update d.pivot M ok.ins hx.row hy.col
  change d.pivot.eliminate (d.after M) x y = M x y at eq
  rw [Pivot.eliminate,Pf.nonzero _ (diagonal ok),inv_one,mul_one] at eq
  exact eq.symm.trans ((show ∀ a b : Bit, a - b = a+b by decide) _ _)

end GMP.Panels.Harmonic
