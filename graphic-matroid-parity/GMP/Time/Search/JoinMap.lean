import GMP.Time.Search.GrowMap

/-!
# Two upper registrations

At a reuse the pending vertex of the common block is the old bud.
At a pivot the two reserved names are singleton blocks. No old
nontrivial block on a strict arm needs a second name.
-/

namespace GMP.Search.Change

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Climb

variable {n m k : ℕ} {x y g z b : Node n m} {t w : State (Node n m) Bit}
  {A : UMP.PairMatrix Bit n m} {s : UMP.Selection m} {f : Fork (Node n m)}
  {d : Plan} {xs : List (Node n m)} {live : Node n m → Bool}

theorem map_reuse (scan : (config A s).MergeScan t k x y)
    (found : t.fork x y = some f) (diff : f.left ≠ f.right) :
    let c := config A s
    CutMap t (c.reuse t k x y f) (reusePlan t k x y f)
      (batch c t f) (t.block f.left) (f.inside t) := by
  intro c
  have forest := scan.step.ready.good.2.2.1
  have track := forest.tracked
  obtain ⟨name,_⟩ := track.names.two _ _ (track.exits.last found) (track.exits.right found)
    diff (t.fork_spec found).1
  have self := scan.step.ready.good.1.2.2.fixed f.left
  have e := entrances (bank A s) scan found
  refine ⟨rfl,self,?_,?_,?_,rfl,fun _ _ => rfl⟩
  · obtain ⟨lx,ly,_⟩ := scan.contacts (bank A s)
    exact fun hz => Config.fork_misses found (forest.simple _ lx) (forest.simple _ ly)
      self (mem_batch.mp hz).1
  · intro z
    rw [e.inside,mem_batch]
    simp [diff]
  · intro z
    change (if f.inside t z then t.bud f.left else t.block z) = _
    rw [name]

theorem map_arm (scan : (config A s).MergeScan t k x y)
    (found : t.fork x y = some f) (arm : (config A s).NewArm t f g) :
    let c := config A s
    let u := c.step t f g
    CutMap t (c.insertArm t k x y f u) (insertPlan A s t k x y f g)
      (batch c t f ++ [u.tip]) u.bud u.inside := by
  intro c u
  have ready := scan.step.ready.good
  have names := ready.2.2.1.tracked.names
  have core := (bank A s).beforeChart.core _ ready
  have sp := (bank A s).beforeChart.space _ ready
  have e := entrances (bank A s) scan found
  have free : t.labeled u.bud = false := sp.spare _
  have ne : u.bud ≠ u.tip := by
    intro eq
    have diff : c.base u.bud ≠ c.base u.tip := by
      change c.base (c.reserve t.used (!c.base f.left)) ≠ c.base (c.reserve t.used (c.base f.left))
      rw [sp.side,sp.side]
      simp
    exact diff (congrArg c.base eq)
  refine ⟨?_,names.waiting _ free,?_,?_,fun _ => rfl,?_,?_⟩
  · have nz : (insertPlan A s t k x y f g).bud ≠ 0 := ne_of_gt (positive u.bud)
    simp only [seed,branch,Cost.eq,decide_eq_false nz,Bool.false_eq_true,ite_false,ret]
    rfl
  · rw [List.mem_append,List.mem_singleton]
    exact fun h => Or.elim h (fun hz => (Roll.Upper.old_batch (bank A s) scan found arm hz).1 rfl) ne
  · intro z
    have hb : t.block z = u.bud ↔ z = u.bud := reserve_name core names sp _ _
    have ht : t.block z = u.tip ↔ z = u.tip := reserve_name core names sp _ _
    rw [List.mem_append,List.mem_singleton,hb,ht,mem_batch]
    simp only [u,Config.make,Bool.or_eq_true,beq_iff_eq,e.inside,arm.same]
    tauto
  · change num (t.redirect u u.bud) =
      if num f.left ≠ 0 then num f.left else num (t.parent u.bud)
    rw [ite_eq_left (ne_of_gt (positive f.left)),State.redirect,ite_eq_left (.inl rfl)]
    rfl
  · intro z out
    have detail : f.inside t z = false ∧ z ≠ u.bud ∧ z ≠ u.tip := by
      simpa [u,Config.step,Config.make,and_assoc] using out
    change t.redirect u z = _
    simp [State.redirect,detail.2.1,detail.2.2,out]

theorem Action.map (a : Action A s t k x y w d xs live) (ok : valid A s t) :
    ∃ b mask, CutMap t w d xs b mask := by
  cases a with
  | discover h both =>
    cases both
    · exact ⟨_,_,map_ordinary h ok.2.2.1.tracked.names⟩
    exact ⟨_,_,map_instant h ok.2.2.1.tracked.names⟩
  | reuse scan found diff => exact ⟨_,_,map_reuse scan found diff⟩
  | insert scan found arm => exact ⟨_,_,map_arm scan found arm⟩

theorem Action.lump (a : Action A s t k x y w d xs live) (ok : valid A s t) :
    ∃ b, Lump t w d xs b := by
  obtain ⟨b,_,h⟩ := a.map ok
  exact ⟨b,h.of_mask ok.1.2.2.1⟩

end GMP.Search.Change
