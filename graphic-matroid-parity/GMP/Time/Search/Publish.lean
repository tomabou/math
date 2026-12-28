import GMP.Time.Search.Roster

/-!
# Joint update of the path references and the ordered active lists

The return value still owns the predecessor array and roll. They
can be moved into the next part of the mutation without copying.
-/

namespace GMP.Search.Roll

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Routes

abbrev Tables := Array ℕ × Timeline.Table × Paths

def publish (w : (Plan × Data) × Tables) : Run (Data × Tables) :=
  Cost.bind (Cost.frame compile (w.2.2,w.1.1,w.2.1,w.1.2)) fun z =>
  Cost.bind (Cost.frame Paths.run ((z.1.1,z.2.1),z.2.2,z.1.2)) fun u =>
  Cost.bind (Cost.frame register ((u.1.2.1,u.2.2),u.1.2.2,u.1.1)) fun v =>
  ret (v.2.1,v.1.1,v.2.2,v.1.2)

theorem publish_checked : Checked Bit publish := by
  certify_cost [compile_checked,Paths.run_checked,register_checked]

variable {n m : ℕ} {xs : List (Node n m)} {t w : State (Node n m) Bit}
  {d : Plan} {a : Array ℕ} {c : Config (Node n m)} {live : Node n m → Bool}
  {z : Timeline.Table} {p : Paths} {V : ℕ → UMP.Selection m} {r : Data}

theorem Roster.publish (h : Roster c t w xs live) (pre : c.ChartSource t) (post : Config.Forest w)
    (ok : Timeline.Stores z t.vl) (img : Image p t V) (diag : Diagram t w d)
    (source : Sources t d xs a) (roll : r = Roll.encode (c.height w) live xs) :
    let out := Roll.publish ((d,r),a,z,p)
    out.1.1 = r ∧ out.1.2.1 = a ∧
      Timeline.Stores out.1.2.2.1 w.vl ∧ (∃ U, Image out.1.2.2.2 w U) ∧
      out.2 + Timeline.amount out.1.2.2.1 ≤ 18 + 120*xs.length + Timeline.amount z := by
  subst r
  obtain ⟨cmd,cost⟩ := source.compile (c.height w) live
  obtain ⟨_,tape,val⟩ := diag.run (h.serial d) img
  change (Paths.run (queue t d xs,p)).2 ≤ 1 + 21*xs.length at tape
  obtain ⟨same,record,time⟩ := h.slots pre post ok
  simp only [Roll.publish,Cost.bind,Cost.frame,ret,cmd]
  exact ⟨same,trivial,record,val,by omega⟩

end GMP.Search.Roll
