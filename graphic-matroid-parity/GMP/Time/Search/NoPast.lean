import GMP.Time.Search.Past

/-!
# No new past contact in either HI phase

The branch for an immediate insertion also uses the second old
endpoint. Both endpoints satisfy the old open bound. There is no
extra assumption about contacts which are already internal.
-/

namespace GMP.Search.Physical

open UMP UMP.HI GMP.Graphic

variable {V : Type} [DecidableEq V] [Fintype V] {c : Config V} {s t : State V Bit}
  {x y z v : V} {k a b r i j : ℕ} {M : V → V → Bit} {p : V → Code V}

theorem Chart.free_zero (u : Chart c M s p) (core : c.Core s)
    (openBound : c.model.OpenBound s k)
    (slot : c.model.vl s a i = some v) (earlier : a < k)
    (inp : (c.model (F := Bit)).input j = some y) (un : c.model.unseen s y = true) :
    value M (p y) (p v) = 0 := by
  have h := u.unseen core (core.ord.slots _ _ _ slot).1 un
  rw [value_symm,u.unknown _ ((core.virgin inp un).1.fresh y (.inl rfl)).1,h]
  exact zero fun e => earlier.not_ge (openBound _ _ _ ⟨v,y,slot,inp,un,edge_iff.mpr e⟩)

theorem Discovery.zero (h : Discovery c s k x y) (u : Chart c M s p)
    (old : value M (p y) (p v) = 0) (other : value M (p (c.mate y)) (p v) = 0) :
    value M (discoverCode c s M p x y (c.model.edge s x (c.mate y)) (c.mate y)) (p v) = 0 := by
  let d := c.make s x y (c.pair y)
  cases e : c.model.edge s x (c.mate y) with
  | false => exact other
  | true =>
    change value M (patch d M p (c.mate y) (c.mate y)) (p v) = 0
    have oldMate : d.old (c.mate y) := h.valid.old_of_adj (edge_iff.mp e).symm
    by_cases same : c.mate y = d.g
    · rw [same,patch_g h.valid,value_nil]
    rw [patch_old oldMate same]
    split
    · have line := h.line
      have mate := u.unknown _ (line.fresh (c.mate y) (.inr rfl)).1
      have first := u.unknown _ (line.fresh y (.inl rfl)).1
      have m : (p (c.mate y)).2 = none := by rw [mate]; rfl
      have f : (p d.g).2 = none := by change (p y).2 = none; rw [first]; rfl
      rw [value_both m f,other,zero_add]
      exact old
    · exact other

theorem discover_release (h : Discovery c s k x y)
    (inp : (c.model (F := Bit)).input j = some y) (un : c.model.unseen s y = true)
    (flag : Bool) (post : c.model.vl (c.discover s k x y flag) r i = some z)
    (fresh : c.model.vl s r i ≠ some z) :
    z = c.mate y ∧ r = k+1 := by
  obtain ⟨_,slot⟩ := h.slot
  obtain ⟨_,lo⟩ := h.core.lower_data h.space flag slot inp un
  have read := h.core.grow_read (k := k) (u := x) h.space h.line flag
  have app := lo.append read un
  have live : (c.model (F := Bit)).line y z := by
    by_contra n
    exact fresh ((app.slots read.old read.unseen read.apart).kept _ _ _ post n)
  obtain ⟨_,mem,eq⟩ := app.at_end post live
  have idz := List.mem_singleton.mp mem
  rw [idz] at eq
  exact ⟨idz,eq.symm.trans lo.level⟩

theorem discover_safe (u : Chart c M s p) (h : Discovery c s k x y)
    (openBound : c.model.OpenBound s k)
    (inp : (c.model (F := Bit)).input j = some y) (un : c.model.unseen s y = true) :
    let flag := c.model.edge s x (c.mate y)
    NoPast c M k s (c.discover s k x y flag) (discoverCode c s M p x y flag) := by
  intro flag r i z post fresh a b v slot past
  obtain ⟨rfl,rfl⟩ := discover_release h inp un flag post fresh
  have earlier : a < k := by omega
  rw [(h.advance u flag).fixed _ (h.core.ord.slots _ _ _ slot).1]
  obtain ⟨_,high⟩ := h.slot
  obtain ⟨_,lo⟩ := h.core.lower_data h.space flag high inp un
  obtain ⟨_,other⟩ := lo.found
  exact h.zero u (u.free_zero h.core openBound slot earlier inp un)
    (u.free_zero h.core openBound slot earlier other lo.unseen)

/-- Uniform no-past theorem for a single actual mutation. -/
theorem safe (u : Chart c M s p) (bank : c.Bank)
    (step : c.model.Mutation c.ChartSource s k t) :
    ∃ q, Advances c M s t p q ∧ NoPast c M k s t q := by
  have core := bank.beforeChart.core _ step.ready.good
  have space := bank.beforeChart.space _ step.ready.good
  have bound := step.ready.free
  cases step with
  | grow _ _ _ slot inp un edge =>
    have h := Discovery.of_scan core space slot inp un edge
    exact ⟨_,h.advance u _,discover_safe u h bound inp un⟩
  | @blossom h i j x y scan kh hh hi hj high low edge sep same =>
    have m : c.MergeScan s k x y := ⟨h,i,j,scan,kh,hh,hi,hj,high,low,edge,sep,same⟩
    exact ⟨_,merge_advance bank m u,merge_safe u bank m⟩

end GMP.Search.Physical

