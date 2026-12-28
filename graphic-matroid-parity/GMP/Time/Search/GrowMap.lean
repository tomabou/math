import GMP.Time.Search.CutMap

/-!
# Two lower registrations

The seed is the old upper endpoint on ordinary discovery and the
new bud on an immediate pivot. In the latter case both old names
and the fresh tip appear on the label roll.
-/

namespace GMP.Search.Change

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Climb

variable {n m k : ℕ} {x y z : Node n m} {t : State (Node n m) Bit}
  {A : UMP.PairMatrix Bit n m} {s : UMP.Selection m} {c : Config (Node n m)}

theorem pair_mem (h : Physical.Discovery c t k x y) (names : Config.BudNames t)
    (z : Node n m) :
    c.pair y z = true ↔ t.block z = y ∨ t.block z = c.mate y := by
  obtain ⟨hk,hl⟩ := h.line.fresh y (.inl rfl)
  obtain ⟨km,lm⟩ := h.line.fresh (c.mate y) (.inr rfl)
  rw [virgin_name h.core names hk hl,virgin_name h.core names km lm]
  simp [Config.pair]

theorem map_ordinary (h : Physical.Discovery (config A s) t k x y) (names : Config.BudNames t) :
    let c := config A s
    CutMap t (c.discover t k x y false) (lowerPlan A s t k x y false)
      (Roll.Lower.labels c t x y false) y (c.pair y) := by
  intro c
  refine ⟨rfl,names.waiting _ (h.line.fresh _ (.inl rfl)).2,?_,?_,fun _ => rfl,?_,?_⟩
  · exact fun hz => (Roll.Lower.mate_ne h) (List.mem_singleton.mp hz).symm
  · intro z
    simpa [Roll.Lower.labels] using pair_mem h names z
  · change num (if c.pair y y then x else t.parent y) =
      if num x ≠ 0 then num x else num (t.parent y)
    simp [Config.pair,ne_of_gt (positive x)]
  · intro z out
    exact ite_eq_right (by simp [out])

theorem map_instant (h : Physical.Discovery (config A s) t k x y) (names : Config.BudNames t) :
    let c := config A s
    let u := c.make t x y (c.pair y)
    CutMap t (c.discover t k x y true) (lowerPlan A s t k x y true)
      (Roll.Lower.labels c t x y true) u.bud u.inside := by
  intro c u
  have free : t.labeled u.bud = false := h.space.spare _
  have ne : u.bud ≠ u.tip := by
    intro eq
    have diff : c.base u.bud ≠ c.base u.tip := by
      change c.base (c.reserve t.used (!c.base x)) ≠ c.base (c.reserve t.used (c.base x))
      rw [h.space.side,h.space.side]
      simp
    exact diff (congrArg c.base eq)
  have off : c.real u.bud = false := h.space.dummy _
  have ny : u.bud ≠ y := fun e => Bool.noConfusion (off.symm.trans (e.symm ▸ h.real))
  have nm : u.bud ≠ c.mate y := fun e => Bool.noConfusion (off.symm.trans (e.symm ▸ h.mate))
  have inc (z : Node n m) : u.inside z = true ↔
      t.block z = y ∨ t.block z = c.mate y ∨ t.block z = u.bud ∨ t.block z = u.tip := by
    have hb : t.block z = u.bud ↔ z = u.bud := reserve_name h.core names h.space _ _
    have ht : t.block z = u.tip ↔ z = u.tip := reserve_name h.core names h.space _ _
    rw [hb,ht]
    have localPair : c.pair y z = true ↔ t.block z = y ∨ t.block z = c.mate y := pair_mem h names z
    simp only [u,Config.make,Bool.or_eq_true,beq_iff_eq,localPair]
    tauto
  refine ⟨?_,names.waiting _ free,?_,?_,?_,?_,?_⟩
  · have nz : (lowerPlan A s t k x y true).bud ≠ 0 := ne_of_gt (positive u.bud)
    simp only [seed,branch,Cost.eq,decide_eq_false nz,Bool.false_eq_true,ite_false,ret]
    rfl
  · change u.bud ∉ [c.mate y,y,u.tip]
    simp [nm,ny,ne]
  · intro z
    change u.inside z = true ↔ t.block z = u.bud ∨ t.block z ∈ [c.mate y,y,u.tip]
    rw [inc]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    tauto
  · intro z
    change (if u.inside z then u.bud else if c.pair y z then y else t.block z) = _
    by_cases hz : u.inside z = true
    · rw [ite_eq_left hz,ite_eq_left hz]
    have out : c.pair y z ≠ true := fun pair => hz (by
      simp [u,Config.make,pair])
    rw [ite_eq_right out]
  · change num ((c.prepare t x y).redirect u u.bud) =
      if num x ≠ 0 then num x else num (t.parent u.bud)
    rw [ite_eq_left (ne_of_gt (positive x)),State.redirect,ite_eq_left (.inl rfl)]
    rfl
  · intro z out
    change (c.prepare t x y).redirect u z = t.parent z
    have detail : c.pair y z = false ∧ z ≠ u.bud ∧ z ≠ u.tip := by
      simpa [u,Config.make,and_assoc] using out
    simp [State.redirect,detail.2.1,detail.2.2,Config.prepare,detail.1,out]

end GMP.Search.Change
