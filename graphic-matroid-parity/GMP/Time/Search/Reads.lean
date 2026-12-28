import GMP.Time.Search.Core

/-!
# Slot and contact expressions

Empty slots, including indices beyond an active vector, always
read as zero. Every actual endpoint has a strictly positive number.
Contact tests are interpreted only after checking separation.
-/

namespace GMP.Search.Change.Core

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Climb

def slot (s : Core × ℕ × ℕ) : Run ℕ :=
  Cost.bind (Arena.sizeAt (s.1.data.slots.2,s.2.1)) fun c =>
  branch (Cost.lt s.2.2 c)
    (fun _ => Arena.atIndex (s.1.data.slots.2,s.2))
    (fun _ => ret 0)

def target (s : Core × ℕ) := Cost.read s.1.input s.2 0

def adjacent (s : Core × ℕ × ℕ) : Run Bool :=
  Cost.bind (Probe.lookup (s.1.data.witness,s.2)) fun b =>
  Cost.bind (Cost.isZero b) Cost.neg

def disjoint (s : Core × ℕ × ℕ) : Run Bool :=
  Cost.bind (Guide.look (s.1.guide,s.2.1)) fun x =>
  Cost.bind (Guide.look (s.1.guide,s.2.2)) fun y =>
  Cost.bind (Cost.eq x.1 y.1) Cost.neg

def unseen (s : Core × ℕ) : Run Bool :=
  Cost.bind (Cost.read s.1.data.tags s.2 (Tags.Entry.idle false)) fun x =>
  Cost.bind (Cost.neg x.known) fun b =>
  Cost.bind (Cost.eq x.source 0) (Cost.conj b)

def common (s : Core × ℕ × ℕ) : Run Bool :=
  Cost.bind (Cost.read s.1.data.tags s.2.1 (Tags.Entry.idle false)) fun x =>
  Cost.bind (Cost.read s.1.data.tags s.2.2 (Tags.Entry.idle false)) fun y =>
  Cost.eq x.source y.source

theorem slot_checked : Expr Bit slot := by
  certify_cost [Arena.size_checked,Arena.read_checked]

theorem target_checked : Expr Bit target := by certify_cost

theorem adjacent_checked : Expr Bit adjacent := by certify_cost [Probe.lookup_checked]

theorem disjoint_checked : Expr Bit disjoint := by certify_cost [Guide.look_checked]

theorem unseen_checked : Expr Bit unseen := by unfold unseen Tags.Entry.idle; certify_cost

theorem common_checked : Expr Bit common := by unfold common Tags.Entry.idle; certify_cost

theorem slot_cost (q : Core) (k i : ℕ) : (slot (q,k,i)).2 ≤ 10 := by
  by_cases h : i < Arena.count q.data.slots.2 k <;>
    simp [slot,Cost.bind,Arena.size_eq,Arena.read_eq,branch,Cost.lt,h,ret]

theorem adjacent_cost (q : Core) (x y : ℕ) : (adjacent (q,x,y)).2 ≤ 168 := by
  have p : (Probe.lookup (q.data.witness,x,y)).2 ≤ 164 :=
    Probe.lookup_cost q.data.rows q.data.codes x y
  simp only [adjacent,Cost.bind,Cost.isZero,Cost.neg]
  omega

variable {n m k h i j : ℕ} {x y : Node n m} {t : State (Node n m) Bit}
  {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {fn : Node n m → Physical.Code (Node n m)} {q : Core}

namespace Ready

variable (a : q.Ready G s t fn)
include a

theorem slot_val (k i : ℕ) : (slot (q,k,i)).1 = ((t.vl.read k i).map num).getD 0 := by
  have len := a.directory.group.slots.len k
  simp only [slot,Cost.bind,Arena.size_eq,len,Cost.lt,branch,Arena.read_eq,ret]
  cases e : t.vl.read k i with
  | some x =>
    rw [decide_eq_true (VL.bound e),ite_eq_left rfl,a.directory.group.slots.read e]
    rfl
  | none =>
    have h : ¬ i < t.vl.size k := Nat.not_lt.mpr (List.getElem?_eq_none_iff.mp e)
    simp [h]

theorem target_val (j : ℕ) :
    (target (q,j)).1 = (((config G.matrix s).input[j]?).map num).getD 0 := by
  simp only [target,Cost.read,← Array.getElem?_toList,a.list,List.getElem?_map]

theorem adjacent_val (hs : UMP.Independent G.matrix s) (sep : t.block x ≠ t.block y) :
    (adjacent (q,num x,num y)).1 = edge t.A x y := by
  obtain ⟨T⟩ := a.directory.chart
  have eq : (Probe.lookup (q.data.witness,num x,num y)).1 = Physical.bit t.A x y :=
    Probe.lookup_correct T hs a.directory.codes a.directory.physical sep
  cases e : edge t.A x y <;>
    simp [adjacent,Cost.bind,Cost.isZero,Cost.neg,eq,Physical.bit,e]

theorem disjoint_val (x y : Node n m) :
    (disjoint (q,num x,num y)).1 = true ↔ t.block x ≠ t.block y := by
  have eq (v : Node n m) : q.guide.block (num v) = num (t.block v) :=
    a.directory.group.guide.models.name_eq v
  simp [disjoint,Cost.bind,Guide.look_eq,Cost.eq,Cost.neg,eq,Names.injective.eq_iff]

theorem unseen_val (y : Node n m) :
    (unseen (q,num y)).1 = true ↔ (machine G.matrix s).unseen t y = true := by
  have b := a.directory.flags.tags.unseen (z := y) a.directory.ok.2.2.1
  change ((! (Tags.get q.data.tags (num y)).known) &&
    decide ((Tags.get q.data.tags (num y)).source = 0)) = true ↔ _
  rw [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq]
  exact b

theorem common_val (lx : t.labeled x = true) (ly : t.labeled y = true) :
    (common (q,num x,num y)).1 = true ↔ (machine G.matrix s).sameRoot t x y = true := by
  exact (iff_of_eq decide_eq_true_eq).trans (a.directory.flags.tags.same lx ly a.directory.ok.2.2.1)

end Ready
end GMP.Search.Change.Core
