import GMP.Common.Route

namespace GMP.Panels.Charted

open GMP.Graphic GMP.Search UMP.HI UMP.HI.Config Finset

variable {V : Type} [DecidableEq V] {c : Config V}
  {s t : State V Bit} {k : ℕ} {d : Step2 V} {b : V} {e : V × V}
  {M : V → V → Bit} {p : V → Physical.Code V} {f : V × V → V} {x y : V}
  {C E : V → Bit}

open scoped Classical


theorem Tagged.patch (prev : Tagged s p f) (w : Woods c s p)
    (ins : Physical.Insertion c s t d b) (chart : Physical.Chart c M s p)
    (dummy : t.dummy = Insert.insert (d.tip,d.bud) s.dummy)
    (tips : TipPaths s) (bank : c.Census s) (walls : TipWalls s)
    (rb : c.real d.bud = false) (rt : c.real d.tip = false) :
    ∃ r, Tagged t (Physical.patch d M p b) r := by
  obtain ⟨a,head,_⟩ := Woods.root ins chart
  refine ⟨retag d f a,?_⟩
  intro j P close x hit px
  rcases Woods.arc ins chart hit with ⟨_,e⟩|⟨_,_,old,g,_,_⟩
  · obtain ⟨y,claim,py⟩ := prev j P (up_old ins dummy tips close) x e px
    have keep := Woods.old_of_first ins chart bank walls rb rt (w.paired e).1 claim
    by_cases moved : y = d.g
    · subst y
      have eq : a = j := Option.some.inj ((congrArg Prod.fst head).symm.trans claim)
      subst a
      exact ⟨d.bud,by rw [Physical.patch_bud,claim],
        up_new ins dummy close py ins.ok.gone ins.ok.arc.symm⟩
    exact ⟨y,(Woods.retain keep moved).trans claim,py⟩
  · have eq : a = j := Option.some.inj (congrArg Prod.fst (head.symm.trans g))
    subst a
    obtain ⟨inside,adj⟩ := Woods.new_head ins chart hit old
    exact ⟨d.bud,by rw [Physical.patch_bud,g]; rfl,up_new ins dummy close px inside adj⟩

open GMP.Search.Ordered.Input UMP.HI.Reverse

theorem tagged {n m : ℕ} {A : UMP.PairMatrix Bit n m} {s : UMP.Selection m}
    {t : State (Node n m) Bit} {p : Change.PhysicalMap n m}
    (run : Change.Lineage A s t p) : ∃ f, Tagged t p f := by
  induction run with
  | start => exact ⟨Prod.fst, by simp [Tagged,Physical.unit]⟩
  | plain prev ok old disc post ih =>
    obtain ⟨r,h⟩ := ih
    exact ⟨r,h.stable rfl rfl⟩
  | both prev ok old disc post ih =>
    obtain ⟨r,h⟩ := ih
    exact h.patch (woods prev) disc.insertion old rfl (tips ok)
      (previous ok).1 (previous ok).2 rfl rfl
  | reuse prev ok old scan found diff post ih =>
    obtain ⟨r,h⟩ := ih
    exact ⟨r,h.stable rfl rfl⟩
  | insert prev ok old scan found arm post ih =>
    obtain ⟨r,h⟩ := ih
    have bank : (config A s).Bank := setup_bank (by omega)
    exact h.patch (woods prev) (Physical.arm bank scan found arm) old rfl
      (tips ok) (previous ok).1 (previous ok).2 rfl rfl

end GMP.Panels.Charted
