import GMP.Time.Search.Select

/-!
# Materializing a complete numerical mutation plan

A preparation borrows the guide and slot stamps, retaining the
timestamped climbing workspace for the next merge. The same paid roll
serves the path computation, slot append and block contraction.
-/

namespace GMP.Search.Change

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Climb Climb.Blend

abbrev Sources := Guide × Workspace × Stamps
abbrev Packet := (Plan × Roll.Data) × Sources

def prepareLower (w : (Call × ℕ × Bool) × Sources) : Run Packet :=
  Cost.bind (lower w.1) fun d =>
  Cost.bind (Cost.frame Roll.Lower.create ((d,w.2),d.lowerArgs)) fun u =>
  ret ((u.1.1,u.2),u.1.2)

theorem prepareLower_checked : Checked Bit prepareLower := by
  unfold prepareLower Plan.lowerArgs
  certify_cost [lower_checked,Roll.Lower.create_checked]

theorem prepareLower_val (z : Call) (v : ℕ) (both : Bool) (a : Sources) :
    let d := (lower (z,v,both)).1
    (prepareLower ((z,v,both),a)).1 = ((d,(Roll.Lower.create d.lowerArgs).1),a) := by
  rfl

theorem prepareLower_cost (z : Call) (v : ℕ) (both : Bool) (a : Sources) :
    (prepareLower ((z,v,both),a)).2 ≤ 34 := by
  let d := (lower (z,v,both)).1
  have := lower_cost z v both
  have := (Roll.Lower.create_spec d.round d.y d.peer d.tip).2
  simp only [prepareLower,Cost.bind,Cost.frame,ret,Plan.lowerArgs]
  unfold d at *
  omega

abbrev Bundle := (Plan × Array ℕ) × Working

def collect (w : Call × Working) : Run Bundle :=
  Cost.bind (upper w) fun d =>
  Cost.bind (Cost.frame gather (d,w.2)) fun u =>
  ret ((u.1,u.2.2),u.2.1)

theorem collect_checked : Checked Bit collect := by certify_cost [upper_checked,gather_checked]

def pack (w : Bundle) : Run Packet :=
  let a := w.2.1
  Cost.bind (Cost.frame Roll.Upper.create
    ((w.1.1,a.guide.rep,a.guide.label,a.work),(w.1.1.upperArgs,w.2.2,a.guide.parent),w.1.2))
    fun v =>
  ret ((v.1.1,v.2.2),(v.1.2.1,v.1.2.2.1,v.2.1.2.2),v.1.2.2.2,v.2.1.2.1)

theorem pack_checked : Checked Bit pack := by
  unfold pack Plan.upperArgs
  certify_cost [Roll.Upper.create_checked]

def prepareUpper (w : Call × Sources) : Run Packet :=
  Cost.bind (Cost.frame Found.find
    ((w.1,w.2.2.2),(w.1.x,w.1.y),w.2.1,w.2.2.1)) fun z =>
  Cost.bind (collect (z.1.1,z.2,z.1.2)) pack

theorem prepareUpper_checked : Checked Bit prepareUpper := by
  certify_cost [Found.find_checked,collect_checked,pack_checked]

def roll (d : Plan) (r : Found) (p : Stamps) (v : Array ℕ) :=
  (Roll.Upper.create ((d.upperArgs,p,r.guide.parent),v)).1.2

theorem pack_spec (d : Plan) (v : Array ℕ) (r : Found) (p : Stamps) :
    (pack ((d,v),r,p)).1 = ((d,roll d r p v),r.guide,r.work,p) ∧
    (pack ((d,v),r,p)).2 ≤ 16 + 23*v.size := by
  obtain ⟨e,c⟩ := Roll.Upper.create_spec (d.upperArgs,p,r.guide.parent) v
  simp only [pack,Cost.bind,Cost.frame,ret,e,roll]
  exact ⟨trivial,by omega⟩

variable {n m l k : ℕ} {x y : Node n m} {t : UMP.HI.State (Node n m) Bit}
  {c : Config (Node n m)} {f : Fork (Node n m)} {p : Stamps} {q : Guide} {r : Found} {a : Workspace}
  {M : Node n m → Node n m → Bit}

theorem collect_spec (bank : c.Bank) (scan : c.MergeScan t k x y)
    (found : t.fork x y = some f) (loc : Located p t.vl)
    (nd : c.roots.Nodup) (hist : c.Changes c.ChartSource (c.start M) l t)
    (h : q.Models t) (data : r.Matches q t f) :
    let z := call t k x y
    let d := (upper (z,r,p)).1
    (collect (z,r,p)).1 = ((d,Roll.Upper.ids c t f),r,p) ∧
    (collect (z,r,p)).2 ≤ 39 + 36*(batch c t f).length := by
  intro z d
  obtain ⟨out,cost⟩ := loc.gather bank nd hist scan found h data
  rw [← actual_batch bank scan found (quiet hist)] at out
  simp only [collect,Cost.bind,Cost.frame,out,ret,batch_length]
  have := upper_cost z r p
  exact ⟨rfl,by omega⟩

theorem prepareUpper_spec (bank : c.Bank) (scan : c.MergeScan t k x y)
    (found : t.fork x y = some f) (loc : Located p t.vl)
    (nd : c.roots.Nodup) (hist : c.Changes c.ChartSource (c.start M) l t)
    (h : q.Models t) (ready : a.Ready (Tree.capacity n m)) :
    let z := call t k x y
    let u := prepareUpper (z,q,a,p)
    ∃ r, r.Matches q t f ∧
      (let d := (upper (z,r,p)).1
       u.1 = ((d,roll d r p (Roll.Upper.ids c t f)),q,r.work,p)) ∧
      u.2 ≤ 116 + 108*(batch c t f).length := by
  intro z u
  have t0 := of_scan bank scan found
  obtain ⟨data,jump⟩ := Found.find_spec t0 h ready
  let r := (Found.find ((num x,num y),q,a)).1
  obtain ⟨out,cost⟩ := collect_spec bank scan found loc nd hist h data
  let d := (upper (z,r,p)).1
  obtain ⟨packVal,packTime⟩ := pack_spec d (Roll.Upper.ids c t f) r p
  have ids : (Roll.Upper.ids c t f).size = (batch c t f).length := by simp [Roll.Upper.ids]
  rw [ids] at packTime
  rw [← batch_length c] at jump
  refine ⟨r,data,?_,?_⟩
  · unfold u prepareUpper
    simp only [bind_val,Cost.frame]
    change (pack (collect (call t k x y,r,p)).1).1 = _
    rw [out,packVal,data.keep]
  · unfold u prepareUpper
    simp only [bind_cost,Cost.frame]
    change (Found.find ((num x,num y),q,a)).2 +
      ((collect (call t k x y,r,p)).2 + (pack (collect (call t k x y,r,p)).1).2 + 1) + 1 ≤ _
    rw [out]
    unfold d z r at *
    omega

end GMP.Search.Change
