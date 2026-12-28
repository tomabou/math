import GMP.Panels.Glyph

namespace GMP.Panels.Charted

open GMP.Graphic GMP.Search UMP.HI UMP.HI.Config Finset

variable {V : Type} [DecidableEq V] {c : Config V}
  {s t : State V Bit} {k : ℕ} {d : Step2 V} {b : V} {e : V × V}
  {M : V → V → Bit} {p : V → Physical.Code V} {f : V × V → V} {x y : V}

variable (old : Charted c s p f) (ins : Physical.Insertion c s t d b)
  (tips : TipPaths s)

include tips ins

theorem incident (me : e ∈ s.dummy) (x : V) :
    Physical.bit t.A e.1 x = Physical.bit s.A e.1 x := by
  have same : Adj t.A e.1 x ↔ Adj s.A e.1 x := by
    rw [ins.matrix]
    exact ins.ok.unchanged (ins.fresh _ (tips e me).1)
      (fun z hit => ins.whole _ _ ((tips e me).2.1 z hit))
  by_cases u : Adj s.A e.1 x
  · rw [Pf.bit_one (same.mpr u), Pf.bit_one u]
  · rw [Physical.zero (mt same.mp u), Physical.zero u]

include old

theorem patch (chart : Physical.Chart c M s p) (g : p d.g = Physical.unit y)
    (freshB : c.real d.bud = false) (freshT : c.real d.tip = false)
    (live : t.known x = true ∨ c.real x = true) (a : V) :
    glyph (Physical.patch d M p b x) a = (if c.real x then atom x a else 0) +
      (Physical.bit t.A d.tip x * atom y a +
       ∑ e ∈ s.dummy, Physical.bit t.A e.1 x * atom (f e) a) := by
  have equal : (∑ e ∈ s.dummy, Physical.bit t.A e.1 x * atom (f e) a) =
      ∑ e ∈ s.dummy, Physical.bit s.A e.1 x * atom (f e) a :=
    sum_congr rfl fun _ me => by rw [incident ins tips me]
  rw [equal]
  by_cases isBud : x = d.bud
  · subst x
    have hit : Adj t.A d.tip d.bud := ins.matrix ▸ ins.ok.bud_tip.symm
    simp [Physical.patch_bud, g, freshB, Pf.bit_one hit,
      fun z => Physical.zero (fun q : Adj s.A z d.bud => ins.ok.emptyB z q.symm)]
  by_cases isTip : x = d.tip
  · subst x
    have none : ¬Adj t.A d.tip d.tip :=
      ins.matrix ▸ fun q => ins.ok.preserved.flip q rfl
    simp [Physical.patch_tip ins.ok, freshT, Physical.zero none,
      fun z => Physical.zero (fun q : Adj s.A z d.tip => ins.ok.emptyT z q.symm)]
  have prior : d.old x := ⟨isBud, isTip⟩
  rw [patch_old ins chart g prior a,
    old.coordinates _ (live.elim (ins.added _ prior) Or.inr) a]
  ac_rfl

theorem insert (chart : Physical.Chart c M s p)
    (dummy : t.dummy = insert (d.tip,d.bud) s.dummy)
    (freshB : c.real d.bud = false) (freshT : c.real d.tip = false) :
    ∃ r, Charted c t (Physical.patch d M p b) r := by
  obtain ⟨y,g⟩ := chart.pending d.g (ins.heads d.g ins.ok.gone ins.ok.arc.symm).1
  have raw := chart.real (ins.added _ ins.ok.old_g (ins.marked _ ins.ok.gone))
    (z := y) (by rw [g,Physical.uses_unit])
  have fresh : (d.tip,d.bud) ∉ s.dummy :=
    fun q => (ins.fresh _ (tips _ q).1).2 rfl
  let r := Function.update f (d.tip,d.bud) y
  have same (e) (me : e ∈ s.dummy) : r e = f e :=
    Function.update_of_ne (fun eq : e = (d.tip,d.bud) => fresh (eq ▸ me)) _ _
  refine ⟨r, ?_, ?_⟩
  · rw [dummy]
    intro e me
    rcases mem_insert.mp me with rfl | n
    · simpa [r] using raw
    · rw [same _ n]
      exact old.original _ n
  · rw [dummy]
    intro x live a
    rw [sum_insert fresh, show r (d.tip,d.bud) = y from Function.update_self ..,
      old.patch ins tips chart g freshB freshT live a]
    congr 2
    apply sum_congr rfl
    intro e me
    rw [same e me]

end GMP.Panels.Charted
