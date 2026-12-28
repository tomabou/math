import GMP.Local.Bilinear

/-!
# Adding inactive coordinates to meet all tip equations

Fix a region closed under taking the nonbud neighbors of any tip
adjacent to a member. The corrections to a unit in this region
can use only zero labels in that same region.
-/

namespace GMP.Local

open GMP.Search GMP.Panels UMP.HI UMP.HI.Config Finset
open UMP.HI.Reverse UMP.Frozen GMP.Panels.Harmonic

variable {V : Type} [DecidableEq V] [Fintype V] {c : Config V}
  {s t : State V Bit} {k : ℕ} {d : Step2 V} {b : V} {e : V × V}
  {M : V → V → Bit} {p : V → Physical.Code V} {f : V × V → V} {x y : V}
  {C E : V → Bit} {P : V → Prop}

open scoped Classical

def Closed (t : State V Bit) (P : V → Prop) :=
  ∀ e ∈ t.dummy, ∀ x, P x → Adj t.A e.1 x →
    ∀ y, y ≠ e.2 → Adj t.A e.1 y → P y

def NullAt (s : State V Bit) (p : V → Physical.Code V) (P : V → Prop)
    (C : V → Bit) :=
  ∀ x, C x ≠ 0 → s.labeled x = true ∧ glyph (p x) = 0 ∧ P x

def Solution (s : State V Bit) (p : V → Physical.Code V) (P : V → Prop)
    (x : V) (C : V → Bit) :=
  NullAt s p P C ∧ ∀ e ∈ s.dummy, face s C e.1 = Pf.contact s e.1 x

def Restore (s : State V Bit) (p : V → Physical.Code V) :=
  ∀ P, Closed s P → ∀ x, P x → ∃ C, Solution s p P x C

theorem Restore.stable (ok : Restore s p) (mat : t.A = s.A)
    (set : t.dummy = s.dummy) (mono : ∀ x, s.labeled x = true → t.labeled x = true) :
    Restore t p := by
  intro P sub x mem
  obtain ⟨C,live,sol⟩ := ok P (by simpa [Closed,mat,set] using sub) x mem
  refine ⟨C,fun x nz => ⟨mono _ (live x nz).1,(live x nz).2⟩,?_⟩
  simpa only [face,Pf.contact,mat,set] using sol

variable (ins : Physical.Insertion c s t d b)
  (chart : Physical.Chart c M s p)
  (aux : t.dummy = insert (d.tip,d.bud) s.dummy)
  (tips : TipPaths s)

include ins

omit [Fintype V] in
theorem incident (me : e ∈ s.dummy) (tips : TipPaths s) (x : V) :
    Pf.contact t e.1 x = Pf.contact s e.1 x :=
  Charted.incident ins tips me x

omit [Fintype V] in
theorem older (aux : t.dummy = insert (d.tip,d.bud) s.dummy) (tips : TipPaths s)
    (ok : Closed t P) : Closed s P := by
  intro e me x mem adj y ne hit
  have keep (z : V) (a : Adj s.A e.1 z) : Adj t.A e.1 z := by
    rw [ins.matrix]
    exact (ins.ok.unchanged (ins.fresh _ (tips _ me).1)
      (fun q r => ins.whole _ _ ((tips _ me).2.1 q r))).mpr a
  exact ok e (aux ▸ mem_insert_of_mem me) x mem (keep _ adj) y ne (keep _ hit)

omit [Fintype V] in
theorem dissociate (lab : s.labeled x = true) : Pf.contact t d.tip x = 0 := by
  apply Physical.zero
  rw [ins.matrix]
  intro a
  obtain ⟨on,edge⟩ := (ins.ok.tip (ins.fresh _ lab)).mp a
  exact Bool.noConfusion (lab.symm.trans (ins.heads _ on edge.symm).1)

theorem previous_null (q : NullAt s p P C) : face t C d.tip = 0 := by
  apply sum_eq_zero
  intro x _
  by_cases off : C x = 0
  · exact mul_eq_zero_of_right _ off
  exact mul_eq_zero_of_left (dissociate ins (q x off).1) _

include chart in
omit [Fintype V] in
theorem NullAt.next (q : NullAt s p P C) : NullAt t (Physical.patch d M p b) P C := by
  intro x nz
  obtain ⟨lab,off,mem⟩ := q x nz
  exact ⟨ins.mono _ lab,by rw [(ins.advance chart).fixed _ lab,off],mem⟩

end GMP.Local
