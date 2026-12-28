import GMP.Local.Restore

/-!
# A triangular update at each fresh insertion
-/

namespace GMP.Local

open GMP.Search GMP.Panels UMP.HI UMP.HI.Config Finset
open UMP.HI.Reverse UMP.Frozen GMP.Panels.Harmonic

variable {V : Type} [DecidableEq V] [Fintype V] {c : Config V}
  {s t : State V Bit} {k : ℕ} {d : Step2 V} {b : V} {e : V × V}
  {M : V → V → Bit} {p : V → Physical.Code V} {f : V × V → V} {x y : V}
  {C E : V → Bit} {P : V → Prop}

open scoped Classical

omit [DecidableEq V] in
theorem face_add (t : State V Bit) (C E : V → Bit) (x : V) :
    face t (C+E) x = face t C x + face t E x := by
  simp only [face,Pi.add_apply,mul_add,sum_add_distrib]

theorem face_atom (t : State V Bit) (x y : V) :
    face t (atom x) y = Pf.contact t y x := by
  simp [face,atom,mul_ite]

variable (ins : Physical.Insertion c s t d b)
  (chart : Physical.Chart c M s p)
  (aux : t.dummy = insert (d.tip,d.bud) s.dummy)
  (tips : TipPaths s)

include ins

include tips in
theorem Solution.old (sol : Solution s p P x C) (me : e ∈ s.dummy) :
    face t C e.1 = Pf.contact t e.1 x := by
  simp only [face,incident ins me tips]
  exact sol.2 _ me

omit [Fintype V] in
theorem hit : Adj t.A d.tip d.g := by
  rw [ins.matrix]
  exact (ins.ok.tip ins.ok.old_g).mpr ⟨ins.ok.gone,ins.ok.arc⟩

omit [Fintype V] in
theorem root_null (mem : P d.g) :
    NullAt t (Physical.patch d M p b) P (atom d.g) := by
  intro y nz
  obtain rfl : d.g = y := by simpa [atom] using nz
  exact ⟨(ins.heads _ ins.ok.gone ins.ok.arc.symm).2,
    (congrArg glyph (Physical.patch_g ins.ok)).trans Charted.nil,mem⟩

omit ins [Fintype V] in
theorem NullAt.add (l : NullAt s p P C) (r : NullAt s p P E) : NullAt s p P (C+E) := by
  intro y nz
  by_cases off : C y = 0
  · exact r y fun z => nz (by simp [off,z])
  exact l y off

include chart aux tips in
theorem Restore.patch (ok : Restore s p) : Restore t (Physical.patch d M p b) := by
  intro P sub x mem
  have prev := ok P (older ins aux tips sub)
  obtain ⟨C,w⟩ := prev x mem
  by_cases adj : Adj t.A d.tip x
  · have inside : P d.g := sub _ (aux ▸ mem_insert_self _ _) _ mem adj _
      ins.ok.old_g.1 (hit ins)
    obtain ⟨E,r⟩ := prev _ inside
    refine ⟨C + (atom d.g + E),(w.1.next ins chart).add
      ((root_null (p := p) (M := M) ins inside).add (r.1.next ins chart)),?_⟩
    intro e me
    rw [aux] at me
    rcases mem_insert.mp me with rfl|u
    · rw [face_add,face_add,face_atom,previous_null ins w.1,previous_null ins r.1]
      change 0 + (Physical.bit t.A d.tip d.g + 0) = Physical.bit t.A d.tip x
      rw [Pf.bit_one (hit ins),Pf.bit_one adj,zero_add,add_zero]
    rw [face_add,face_add,face_atom,w.old ins tips u,r.old ins tips u,
      CharTwo.add_self_eq_zero,add_zero]
  refine ⟨C,w.1.next ins chart,?_⟩
  intro e me
  rw [aux] at me
  rcases mem_insert.mp me with rfl|u
  · exact (previous_null ins w.1).trans (Physical.zero adj).symm
  exact w.old ins tips u

end GMP.Local
