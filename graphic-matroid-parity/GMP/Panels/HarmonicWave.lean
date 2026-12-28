import GMP.Panels.HarmonicFixed

namespace GMP.Panels.Harmonic

open GMP.Graphic GMP.Search UMP.HI UMP.HI.Config Finset

variable {V : Type} [DecidableEq V] {c : Config V}
  {s t : State V Bit} {k : ℕ} {d : Step2 V} {b : V} {e : V × V}
  {M : V → V → Bit} {p : V → Physical.Code V} {f : V × V → V} {x y : V}
  {C E : V → Bit}

open scoped Classical

open UMP.HI.Reverse UMP.Frozen


variable [Fintype V] {K : Matrix V V Bit} {i : V}

structure Wave (t : State V Bit) (K : Matrix V V Bit) (i : V) (C : V → Bit) : Prop where
  unit : C i = 1
  pure : ∀ x, C x ≠ 0 → x = i ∨ OnDummy t x
  image : ∀ x, face t C x = K x i

theorem atom_wave (t : State V Bit) (i : V) : Wave t (Pf.contact t) i (atom i) where
  unit := by simp [atom]
  pure x e := Or.inl (by simpa [atom,eq_comm] using e)
  image x := by
    simp only [face,atom,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,↓reduceIte]

omit [DecidableEq V] in
theorem Wave.stable (w : Wave s K i C) (mat : t.A = s.A) (set : t.dummy = s.dummy) :
    Wave t K i C where
  unit := w.unit
  pure x nz := by simpa only [OnDummy,set] using w.pure x nz
  image x := by
    simp only [face,Pf.contact,mat]
    exact w.image x

theorem Wave.step (w : Wave s K i C) (ins : Physical.Insertion c s t d b)
    (walls : TipWalls s) (prior : d.old i)
    (dummy : t.dummy = insert (d.tip,d.bud) s.dummy) :
    Wave t K i (extend t d C) := by
  have live (x : V) (nz : C x ≠ 0) : d.old x := by
    rcases w.pure x nz with rfl|⟨e,m,rfl|rfl⟩
    · exact prior
    · exact ins.ok.old_of_adj (walls.own _ m)
    · exact ins.ok.old_of_adj (walls.own _ m).symm
  refine ⟨(outside prior).trans w.unit,?_,fun x =>
    (congrFun (preserve ins live) x).trans (w.image x)⟩
  intro x nz
  by_cases old : d.old x
  · rw [outside old] at nz
    exact (w.pure x nz).imp_right fun ⟨e,m,eq⟩ =>
      ⟨e,dummy ▸ mem_insert_of_mem m,eq⟩
  right
  exact ⟨_,dummy ▸ mem_insert_self ..,by simpa only [Step2.old,not_and_or,not_not,or_comm] using old⟩

end GMP.Panels.Harmonic
