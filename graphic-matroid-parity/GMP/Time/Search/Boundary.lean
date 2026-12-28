import GMP.Time.Search.Code

/-!
# Exactness on the evolving cut

The physical contact need not agree with an internal dictionary
entry. Two distinct blocks after a pivot are either both outside
the cut or on opposite sides. Only old across-block equations are
used in the proof.
-/

namespace GMP.Search.Physical

open UMP UMP.HI GMP.Graphic

variable {V : Type} [DecidableEq V] {A M : V → V → Bit}
  {base : V → Bool} {d : Step2 V} {x y b : V}
  {p : V → Code V} {block next : V → V}

/-- Only the entrances facing the anchor must still be single units. -/
def Clean (d : Step2 V) (A : V → V → Bit) (p : V → Code V) : Prop :=
  ∀ x, d.inside x = true → Adj A x d.c → (p x).2 = none

theorem Sound.cross (s : Sound M A block p) (h : d.Valid base A)
    (w : Whole d block) (two : d.Two A d.g b) (clean : Clean d A p)
    (inside : d.inside x = true) (out : d.inside y = false) :
    value M (patch d M p b x) (patch d M p b y) = bit (d.after A) x y := by
  rw [patch_out h out]
  have prior := s (w.ne inside out)
  have row := s (w.ne h.gone out)
  by_cases bud : x = d.bud
  · subst x
    rw [patch_bud,row,inherit_bit h out]
  by_cases tip : x = d.tip
  · subst x
    rw [patch_tip h,value_nil,zero (h.no_tip out)]
  by_cases retire : x = d.g
  · subst x
    rw [patch_g h,value_nil,zero (h.retired out)]
  have old : d.old x := ⟨bud,tip⟩
  by_cases touch : Adj A x d.c
  · rw [patch_second h s w two inside touch retire,correction h inside out touch,
      value_both (clean x inside touch) (clean _ h.gone h.arc.symm),prior,row]
  · rw [unchanged h s w old touch,prior,untouched old (h.outside out) inside touch]

theorem Sound.advance (s : Sound M A block p) (h : d.Valid base A)
    (w : Whole d block) (two : d.Two A d.g b) (clean : Clean d A p)
    (coarse : ∀ x y, block x = block y → next x = next y)
    (joined : ∀ x y, d.inside x = true → d.inside y = true → next x = next y) :
    Sound M (d.after A) next (patch d M p b) := by
  intro x y ne
  cases hx : d.inside x with
  | true =>
    cases hy : d.inside y with
    | true => exact (ne (joined x y hx hy)).elim
    | false => exact s.cross h w two clean hx hy
  | false =>
    cases hy : d.inside y with
    | true =>
      rw [value_symm,bit_symm]
      exact s.cross h w two clean hy hx
    | false =>
      rw [patch_out h hx,patch_out h hy,same (h.outside hx) (h.outside hy) (hx.trans hy.symm)]
      exact s (mt (coarse x y) ne)

omit [DecidableEq V] in
theorem Sound.coarsen (s : Sound M A block p)
    (coarse : ∀ x y, block x = block y → next x = next y) : Sound M A next p :=
  fun x y e => s (mt (coarse x y) e)

end GMP.Search.Physical

