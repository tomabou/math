import GMP.Press.Stock

/-! # The regenerated path library may have different unused cells -/

namespace GMP.Press

open GMP.Cost GMP.Search GMP.Search.Ordered.Input GMP.Panels UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer GMP.Queries
open GMP.Near.Fixed

variable {n m k c d : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {U : Plugs.Store}
  {W : Type} {prep : Shelf.ReadWords W} {ask : Shelf.Get W} {w : W}
  {v : Tour.History.Data} {cmd : Kernel.Params}

attribute [local irreducible] FrozenChart.pack
variable {w' : W} {ε : Bool}

variable {L' : Trail.Library} {q : ℕ}

def Indexed (q : ℕ) :=
  ∀ {n m k} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
    {t : State (Node n m) Bit} {a : Frozen.Archive} (h : FrozenChart G s t k a),
    Change.Lineage G.matrix s t h.code →
    Trail.Valid h (Trail.prepare (Trail.source h)).1 ∧
      (Trail.prepare (Trail.source h)).2 ≤ q*(1+Tree.capacity n m)*(1+Time.width (Tree.capacity n m))

theorem indexed : ∃ q, Indexed q := Trail.service

theorem directory_spec (sh : Budget.Shape n m k) (line : Change.Lineage G.matrix s t h.code)
    (service : Indexed q) :
    let x := Delta.opening h L w v U cmd ε
    let z := directory x
    Trail.Valid h z.1 ∧ z.2 ≤ (242*q+7000)*(m*Time.width n) := by
  obtain ⟨valid,paid⟩ := service h line
  have a := h.library_correct ε (L := (Trail.prepare (Trail.source h)).1)
    ⟨rfl,paid.trans (sh.prepare q)⟩ cmd
  change Trail.Valid h (paths (h.feed ε cmd)).1 ∧ (paths (h.feed ε cmd)).2 ≤ _
  simp only [paths,Cost.bind,h.stamp_feed]
  change Trail.Valid h (Kernel.library (h.stamped ε cmd)).1 ∧
    6+(Kernel.library (h.stamped ε cmd)).2+1 ≤ _
  rw [a.1,Nat.add_mul]
  have lim : Tree.capacity n m ≤ 21*m := by
    have := sh.pairs
    have := sh.dense
    unfold Tree.capacity
    omega
  have := sh.charged
  have := sh.pairs
  have := a.2
  exact ⟨valid,by omega⟩

theorem data_spec (sh : Budget.Shape n m k) (line : Change.Lineage G.matrix s t h.code)
    (service : Indexed q) (size : v.1.1.size = Tour.room n m)
    (stored : Plugs.Materialized (k,L,h.pack.1.1) U) :
    let x := Delta.opening h L w v U cmd ε
    let z := data x
    Trail.Valid h z.1.1 ∧ z.1.2 = ((a.rows,v.1.1),h.pack.1.1,U) ∧
      z.2 ≤ (242*q+9000)*(m*Time.width n) := by
  obtain ⟨valid,paid⟩ := directory_spec (w := w) (v := v) (cmd := cmd) (L := L)
    (U := U) (ε := ε) sh line service
  obtain ⟨e₁,c₁⟩ := Kernel.duplicate_spec Tree.blank a.rows
  obtain ⟨e₂,c₂⟩ := Kernel.duplicate_spec (0,0) v.1.1
  obtain ⟨e₃,c₃⟩ := Kernel.duplicate_spec Shell.Meta.blank h.pack.1.1
  obtain ⟨e₄,c₄⟩ := Kernel.duplicate_spec Plugs.empty U
  let x := Delta.opening h L w v U cmd ε
  have t : x.2.1.2.2.2.rows = a.rows := rfl
  have u : x.2.2.1.1 = v.1.1 := rfl
  have f : Shelf.ledger x.1 = h.pack.1.1 := rfl
  have z : x.1.1 = U := rfl
  change Trail.Valid h (data x).1.1 ∧ (data x).1.2 = _ ∧ (data x).2 ≤ _
  simp only [data,pair,Kernel.two,Cost.bind,ret,t,u,f,z,e₁,e₂,e₃,e₄]
  rw [size] at c₂
  rw [h.chart.size] at c₁
  change U.size = h.pack.1.1.size ∧ _ at stored
  rw [stored.1,h.row_count] at c₄
  rw [h.row_count] at c₃
  have bound := sh.bound
  have := sh.charged
  have := sh.pairs
  change (directory x).2 ≤ _ at paid
  rw [Nat.add_mul] at paid ⊢
  unfold Tour.room at c₂
  unfold Shell.Meta.numRows Shell.Meta.numRecords Tree.capacity at bound c₃ c₄
  unfold Tree.capacity at c₁
  refine ⟨valid,trivial,?_⟩
  omega

end GMP.Press
