import GMP.Panels.HarmonicExtend

namespace GMP.Panels.Harmonic

open GMP.Graphic GMP.Search UMP.HI UMP.HI.Config Finset

variable {V : Type} [DecidableEq V] {c : Config V}
  {s t : State V Bit} {k : ℕ} {d : Step2 V} {b : V} {e : V × V}
  {M : V → V → Bit} {p : V → Physical.Code V} {f : V × V → V} {x y : V}
  {C E : V → Bit}

open scoped Classical

open UMP.HI.Reverse UMP.Frozen


variable [Fintype V] (ins : Physical.Insertion c s t d b)
include ins

theorem old (prior : d.old x) (live : ∀ y, C y ≠ 0 → d.old y) :
    face t (extend t d C) x = face s C x := by
  rw [updated]
  simp only [face,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  by_cases nz : C y = 0
  · simp [nz]
  rw [undo ins prior (live _ nz),add_mul,add_mul,mul_assoc,mul_assoc]

theorem preserve (live : ∀ y, C y ≠ 0 → d.old y) :
    face t (extend t d C) = face s C := by
  have bi : Bipartite c.base t.A := ins.matrix ▸ ins.ok.preserved
  have zero (x : V) : Pf.contact t x x = 0 := null bi x
  have hit : Pf.contact t d.tip d.bud = 1 :=
    Pf.bit_one (t := t) (ins.matrix ▸ ins.ok.bud_tip.symm)
  have back : Pf.contact t d.bud d.tip = 1 :=
    (Pf.bit_symmetric t d.bud d.tip).trans hit
  have nil (x : V) (empty : ∀ z, ¬Adj s.A x z) : face s C x = 0 :=
    sum_eq_zero fun z _ => mul_eq_zero_of_left (Physical.zero (empty z)) _
  have cancel : ∀ a : Bit, a + a = 0 := by decide
  funext x
  by_cases bud : x = d.bud
  · subst x
    rw [updated,nil _ ins.ok.emptyB,zero,back,zero_mul,one_mul,add_zero,cancel]
  by_cases tip : x = d.tip
  · subst x
    rw [updated,nil _ ins.ok.emptyT,zero,hit,zero_mul,one_mul,add_zero,cancel]
  exact old ins ⟨bud,tip⟩ live

end GMP.Panels.Harmonic

