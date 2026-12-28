import GMP.Time.Search.UpperCode
import GMP.Time.Search.UpperHeight

/-!
# Scalar construction of the exact upper roll

The coded heights, retiree and possible fresh tip all agree with the
actual HI mutation before any of the old tables are overwritten.
-/

namespace GMP.Search.Roll.Upper

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Routes Climb Climb.Blend

variable {n m k : ℕ} {x y g z : Node n m} {t : UMP.HI.State (Node n m) Bit}
  {c : Config (Node n m)} {f : Fork (Node n m)} {p : Stamps} {q : Guide}

theorem at_level (ready : c.ChartSource t) (loc : Located p t.vl) (h : t.Listed z) :
    (stamp p (num z)).1 = c.height t z := by
  obtain ⟨j,hj⟩ := h
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hj
  rw [loc (p := j) (i := i) hi]
  exact (ready.1.1.places.slots j z hj).2.symm

theorem at_parent (bank : c.Bank) (scan : c.MergeScan t k x y)
    (found : t.fork x y = some f) (visible : Visible t)
    (loc : Located p t.vl) (h : q.Models t) (hz : z ∈ batch c t f) :
    (parentKey (p,q.parent) (num z)).1 = c.height t (t.parent z) := by
  have e := entrances bank scan found
  have arr := mem_batch.mp hz
  have known := (scan.found bank found).1.known _ (f.contains _ arr.1)
  rw [parentKey]
  dsimp only
  rw [predecessor e h _ arr]
  exact at_level scan.step.ready.good loc (visible _ ⟨known,arr.2⟩)

def ids (c : Config (Node n m)) (t : UMP.HI.State (Node n m) Bit) (f : Fork (Node n m)) :=
  ((batch c t f).map num).toArray

theorem reused (bank : c.Bank) (scan : c.MergeScan t k x y)
    (found : t.fork x y = some f) (visible : Visible t)
    (loc : Located p t.vl) (h : q.Models t) :
    let v : Inputs := ((k,0,0,0),p,q.parent)
    let w := c.reuse t k x y f
    (create (v,ids c t f)).1 = (v,Roll.encode (c.height w) (active 0 0) (batch c t f)) := by
  intro v w
  rw [(create_spec ..).1]
  have eq : extra v = [] := rfl
  simp only [ids,List.toList_toArray,List.map_map,eq,List.append_nil,Roll.encode,
    Prod.mk.injEq,true_and]
  apply congrArg List.toArray
  apply List.map_congr_left
  intro z hz
  simp only [v,w,Function.comp_apply,item,Params.day,Params.g,
    at_parent bank scan found visible loc h hz,Roll.mark,reuse_height bank scan found hz,
    active_zero]
  simp [(positive z).ne']

theorem inserted (bank : c.Bank) (scan : c.MergeScan t k x y)
    (found : t.fork x y = some f) (m : c.NewArm t f g) (visible : Visible t)
    (loc : Located p t.vl) (h : q.Models t) :
    let d := c.step t f g
    let v : Inputs := ((k,num g,num d.tip,num f.left),p,q.parent)
    let w := c.insertArm t k x y f d
    (create (v,ids c t f)).1 = (v,Roll.encode (c.height w)
      (active (num g) (num d.tip)) (batch c t f ++ [d.tip])) := by
  intro d v w
  rw [(create_spec ..).1]
  obtain ⟨pendingG,eq⟩ := anchor bank scan m
  have listed : t.Listed f.left := eq ▸ visible g pendingG
  have anchorLevel := at_level scan.step.ready.good loc listed
  have tipLevel : c.height w d.tip = c.height t f.left := tip_height m k x y
  have extraEq : extra v = [Roll.mark (c.height w) (active (num g) (num d.tip)) d.tip] := by
    simp [extra,v,Params.tip,Params.anchor,Roll.mark,(positive d.tip).ne',tipLevel,anchorLevel,active]
  simp only [ids,List.toList_toArray,List.map_map,extraEq,Roll.encode,List.map_append,
    List.map_singleton,Prod.mk.injEq,true_and]
  apply congrArg List.toArray
  apply congrArg (· ++ _)
  apply List.map_congr_left
  intro z hz
  have tz : num z ≠ num d.tip := fun b => (old_batch bank scan found m hz).2 (Names.injective b)
  have height : c.height w z = 2*k+1-c.height t (t.parent z) := insert_height bank scan found m hz
  simp [v,Function.comp_apply,item,Params.day,Params.g,at_parent bank scan found visible loc h hz,
    Roll.mark,height,active,tz]

end GMP.Search.Roll.Upper
