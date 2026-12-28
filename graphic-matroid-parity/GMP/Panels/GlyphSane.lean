import GMP.Panels.GlyphWoods

namespace GMP.Panels.Charted

open GMP.Graphic GMP.Search UMP.HI UMP.HI.Config Finset

variable {V : Type} [DecidableEq V] {c : Config V}
  {s t : State V Bit} {k : ℕ} {d : Step2 V} {b : V} {e : V × V}
  {M : V → V → Bit} {p : V → Physical.Code V} {f : V × V → V} {x y : V}
  {C E : V → Bit}

open scoped Classical

open GMP.Search.Ordered.Input UMP.HI.Reverse


def Sane (s : State V Bit) (p : V → Physical.Code V) := ∀ x, (p x).1 = none →
  s.retired x = true ∨ ∃ e ∈ s.dummy, x = e.1

omit [DecidableEq V] in
theorem Sane.stable (good : Sane s p) (ret : t.retired = s.retired)
    (aux : t.dummy = s.dummy) : Sane t p := by
  intro x miss
  rw [ret,aux]
  exact good _ miss

theorem Sane.patch (good : Sane s p) (ins : Physical.Insertion c s t d b)
    (chart : Physical.Chart c M s p)
    (ret : t.retired = (s.pivot d).retired) (aux : t.dummy = (s.pivot d).dummy) :
    Sane t (Physical.patch d M p b) := by
  intro x miss
  by_cases bud : x = d.bud
  · subst x
    obtain ⟨y,g⟩ := chart.pending d.g (ins.heads d.g ins.ok.gone ins.ok.arc.symm).1
    rw [Physical.patch_bud,g] at miss
    contradiction
  rw [ret,aux]
  by_cases tip : x = d.tip
  · exact .inr ⟨_,mem_insert_self _ _,tip⟩
  by_cases head : x = d.g
  · exact .inl (by simp [State.pivot,head])
  rw [Woods.retain ⟨bud,tip⟩ head] at miss
  rcases good _ miss with r|⟨e,me,rfl⟩
  · exact .inl (by simp [State.pivot,r])
  exact .inr ⟨e,mem_insert_of_mem me,rfl⟩

theorem sane {n m : ℕ} {A : UMP.PairMatrix Bit n m} {s : UMP.Selection m}
    {t : State (Node n m) Bit} {p : Change.PhysicalMap n m}
    (run : Change.Lineage A s t p) : Sane t p := by
  induction run with
  | start => exact fun _ h => by contradiction
  | plain prev ok old disc post ih => exact ih.stable rfl rfl
  | both prev ok old disc post ih => exact ih.patch disc.insertion old rfl rfl
  | reuse prev ok old scan found diff post ih => exact ih.stable rfl rfl
  | insert prev ok old scan found arm post ih =>
    have bank : (config A s).Bank := setup_bank (by omega)
    exact ih.patch (Physical.arm bank scan found arm) old rfl rfl

end GMP.Panels.Charted
