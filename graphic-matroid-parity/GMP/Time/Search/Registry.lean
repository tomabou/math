import GMP.Time.Search.Batch

/-!
# Physical registration of one guarded HI operation

The time accounted here includes writes of the code, cut links, lists,
positions, labels, predecessors, physical representatives, and path
commands. Earlier codes of labeled positions are unchanged.
-/

namespace GMP.Search.Change

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Climb

abbrev Registry := Group × Flags × Probe.Witness

namespace Registry

abbrev group (a : Registry) := a.1
abbrev flags (a : Registry) := a.2.1
abbrev witness (a : Registry) := a.2.2
abbrev guide (a : Registry) := a.group.directory.1
abbrev rows (a : Registry) := a.witness.1
abbrev codes (a : Registry) := a.witness.2
abbrev tags (a : Registry) := a.flags.1
abbrev book (a : Registry) := a.flags.2
abbrev slots (a : Registry) := a.group.timeline
abbrev paths (a : Registry) := a.group.paths

def publish (z : Order × Registry) : Run (Order × Registry) :=
  Cost.bind (Cost.frame Group.publish (z.2.2,z.1,z.2.group)) fun u =>
  Cost.bind (Cost.frame Flags.publish ((u.2.2,u.1.2),u.2.1,u.1.1)) fun v =>
  Cost.bind (Cost.frame revise ((v.2.1,v.1.1,v.2.2),v.2.1.1,v.1.2)) fun w =>
  ret (w.1.1,w.1.2.1,w.1.2.2,w.2)

theorem publish_checked : Checked Bit publish := by
  certify_cost [Group.publish_checked,Flags.publish_checked,revise_checked]

variable {n m k : ℕ} {x y : Node n m} {t w : State (Node n m) Bit}
  {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {d : Plan} {xs : List (Node n m)} {live : Node n m → Bool}
  {a : Registry} {r : Roll.Data}
  {fn : Node n m → Physical.Code (Node n m)}

structure Ready (a : Registry) (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m)
    (t : State (Node n m) Bit) (fn : Node n m → Physical.Code (Node n m)) : Prop where
  ok : valid G.matrix s t
  group : a.group.Ready t
  flags : a.flags.Ready G.matrix s t
  chart : Nonempty (Tree.Chart G s a.rows)
  sorted : ∃ high, Tree.Sorted n a.rows high
  physical : Physical.Chart (config G.matrix s) (baseAt G s) t fn
  codes : Probe.Stores a.codes fn

theorem Ready.publish (h : Ready a G s t fn) (hs : UMP.Independent G.matrix s)
    (post : valid G.matrix s w) (act : Action G.matrix s t k x y w d xs live)
    (roll : r = Roll.encode ((config G.matrix s).height w) live xs) :
    let u := Registry.publish ((d,r),a)
    u.1.1 = (d,r) ∧ u.1.2.rows = a.rows ∧
      (∃ g, Ready u.1.2 G s w g ∧
        Physical.Advances (config G.matrix s) (baseAt G s) t w fn g) ∧
      u.2 + u.1.2.group.charge ≤ 282 + 203*xs.length + a.group.charge := by
  obtain ⟨tr,group,one⟩ := h.group.publish h.ok post act roll
  obtain ⟨tc,flags,two⟩ := h.flags.publish h.ok act roll
  obtain ⟨T⟩ := h.chart
  obtain ⟨same,g,good,physical⟩ := act.revise T hs h.codes h.physical
  have cost := revise_cost d a.rows a.codes
  rcases a with ⟨a,b,v,i⟩
  simp only [Registry.group,Registry.flags,Registry.witness,rows,Registry.codes] at tr tc same group flags one two good cost physical T ⊢
  simp only [Registry.publish,Cost.bind,Cost.frame,ret,Registry.group,tr,tc]
  have chart : Nonempty (Tree.Chart G s (revise (d,v,i)).1.1) := by rw [same]; exact ⟨T⟩
  have sorted : ∃ high, Tree.Sorted n (revise (d,v,i)).1.1 high := by rw [same]; exact h.sorted
  exact ⟨trivial,same,⟨g,⟨post,group,flags,chart,sorted,physical.chart,good⟩,physical⟩,by omega⟩

end Registry
end GMP.Search.Change
