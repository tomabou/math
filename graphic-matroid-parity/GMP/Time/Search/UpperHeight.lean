import GMP.Time.Search.Upper

/-!
# Levels used in the upper roll

Each arriving old name uses the level complementary to that of its
predecessor. The fresh tip copies the level of the anchor, which is
itself listed as the old predecessor of the retiring entrance.
-/

namespace GMP.Search.Roll.Upper

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Routes Climb

variable {n m k : ℕ} {x y g z : Node n m} {t : State (Node n m) Bit}
  {c : Config (Node n m)} {f : Fork (Node n m)}

theorem reuse_height (bank : c.Bank) (scan : c.MergeScan t k x y)
    (found : t.fork x y = some f) (hz : z ∈ batch c t f) :
    c.height (c.reuse t k x y f) z = 2*k+1-c.height t (t.parent z) := by
  have r := (scan.found bank found).1
  obtain ⟨h,i,j,cur,_,hh,_,_,high,low,_⟩ := scan
  have core := bank.beforeChart.core _ cur.good
  obtain ⟨lx,ex⟩ := core.ord.slots _ _ _ high
  obtain ⟨ly,ey⟩ := core.ord.slots _ _ _ low
  have arr := mem_batch.mp hz
  have actual : z ∈ t.batch c f := State.batch_mem.mpr arr
  have eq : (c.reuse t k x y f).path z = t.armsPath f x y z :=
    (State.install_new (c := c) (ret := none) actual).1
  rw [Config.height,eq]
  exact Config.armsPath_grant hh (ex ▸ core.mass _ lx) (ey ▸ core.mass _ ly) (r.before arr)

theorem insert_height (bank : c.Bank) (scan : c.MergeScan t k x y)
    (found : t.fork x y = some f) (m : c.NewArm t f g) (hz : z ∈ batch c t f) :
    c.height (c.insertArm t k x y f (c.step t f g)) z = 2*k+1-c.height t (t.parent z) := by
  have r := (scan.found bank found).1
  have old := old_batch bank scan found m hz
  obtain ⟨h,i,j,cur,_,hh,_,_,high,low,_⟩ := scan
  have core := bank.beforeChart.core _ cur.good
  obtain ⟨lx,ex⟩ := core.ord.slots _ _ _ high
  obtain ⟨ly,ey⟩ := core.ord.slots _ _ _ low
  have arr := mem_batch.mp hz
  let d := c.step t f g
  let w := t.pivot d
  have actual : z ∈ w.batch c f :=
    State.batch_mem.mpr ⟨arr.1,by simp [w,State.pivot,arr.2,show z ≠ d.tip from old.2]⟩
  have eq : (c.insertArm t k x y f d).path z = w.armsPath f x y z :=
    (State.install_new (c := c) (ret := some (d.g,d.bud)) actual).1
  have lab : t.labeled (Config.chosen f x y z) = true := by
    unfold Config.chosen; split <;> [exact lx;exact ly]
  have hi : Path.At c.real (w.path x) h := ex ▸ core.pivot_mass m.splice lx
  have lo : Path.At c.real (w.path y) (2*k+1-h) := ey ▸ core.pivot_mass m.splice ly
  rw [Config.height,eq]
  exact Config.armsPath_grant hh hi lo (r.after m.splice m.same rfl arr old lab)

theorem tip_height (new : c.NewArm t f g) (k : ℕ) (x y : Node n m) :
    let d := c.step t f g
    c.height (c.insertArm t k x y f d) d.tip = c.height t f.left := by
  intro d
  have ext : c.Extension t (c.insertArm t k x y f d) d := new.splice.extend
  rw [ext.level _ (.inr rfl),ext.toSplice.level_tip]
  rfl

theorem anchor (bank : c.Bank) (scan : c.MergeScan t k x y) (m : c.NewArm t f g) :
    Config.Pending t g ∧ t.parent g = f.left := by
  have h := scan.step.ready.good
  have core := bank.beforeChart.core _ h
  have ok := m.valid core (bank.beforeChart.space _ h)
  obtain ⟨par,_,un⟩ := core.ord.child m.branch ok.old_g ok.gone ok.arc.symm
  exact ⟨⟨(m.branch.ancestor _ ok.old_g ok.gone).1,Bool.eq_false_iff.mpr un⟩,par⟩

theorem sources_batch {q : Guide} (h : q.Models t) (e : Entrances t f)
    (c : Config (Node n m)) (d : Plan) :
    Sources t d (batch c t f) q.parent :=
  fun z hz => .inr (.inr (predecessor e h z (mem_batch.mp hz)))

theorem sources_insert {q : Guide} (h : q.Models t) (e : Entrances t f)
    (c : Config (Node n m)) (d : Plan) (tip : Node n m) (tag : num tip = d.tip) :
    Sources t d (batch c t f ++ [tip]) q.parent := by
  intro z hz
  rcases List.mem_append.mp hz with old|new
  · exact sources_batch h e c d z old
  · exact .inr (.inl ((congrArg num (List.mem_singleton.mp new)).trans tag))

end GMP.Search.Roll.Upper
