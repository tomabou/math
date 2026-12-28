import GMP.Panels.CutSorted

/-!
# Initializing the per-shell cursors and reserves
-/

namespace GMP.Panels.Cuts.Setup

open GMP.Cost GMP.Shell GMP.Reduction.ArrayCode Ancestry Finset

def header (z : Array ℕ × ℕ) : Run Header :=
  Cost.bind (Cost.read z.1 z.2 0) fun lo =>
  Cost.bind (Cost.add z.2 1) fun j =>
  Cost.bind (Cost.read z.1 j 0) fun hi =>
  ret (lo,hi,lo,lo)

theorem header_expr : Expr Bit header := by certify_cost

def assign (z : Args × Groups) : Run Info :=
  let t := frame (Columns.create header (0,0,0,0)) ((z.1.1,z.2.2),z.2.1,z.1.2.1)
  ((t.1.2.2,t.1.1),t.2)

theorem assign_checked : Checked Bit assign := by
  certify_cost [Checked.frame (W := Nodes × Array ℕ)
    (Columns.create_checked header (0,0,0,0)
      (.pair .index (.pair .index (.pair .index .index))) header_expr)]

def arrange (z : Args) := GMP.Reduction.ArrayCode.keep z (events z.1 z.2.1 z.2.2.1 z.2.2.2)
theorem arrange_checked : Checked Bit arrange := events_checked

def schedule (z : Nodes × ℕ) : Run Info :=
  Cost.bind (Cost.size z.1) fun n =>
  Cost.bind (Cost.add n 1) fun big =>
  Cost.bind (arrange (z.1,n,z.2,big)) assign

theorem schedule_checked : Checked Bit schedule := by
  certify_cost [arrange_checked,assign_checked]

variable {a : Nodes} {L : ℕ} {v : Valid a L} {G : Scheme v.forest} {r : Groups}

def initial : Dates := fun _ => (0,0)

theorem Indexed.calendar (ix : Indexed v G r) :
    Scheduled G initial (Columns.create header (0,0,0,0) (r.1,a.size)).1.2 r.2 := by
  obtain ⟨_,ok,_⟩ := Columns.result (p := header) (x := r.1) (n := a.size) (c := 6)
    (0,0,0,0) (fun _ _ => le_rfl)
  refine ⟨ok.size.trans ix.count.symm,?_⟩
  intro i hi
  refine ⟨(G.lo i,G.lo i),?_,?_⟩
  · rw [ok.get _ (hi.trans_eq ix.count),ix.lower i hi,ix.upper i hi]
    rfl
  · simp only [Window,ancestors,initial,past,future,before,Nat.not_lt_zero,
      decide_false,Bool.not_false,List.filter_false,List.filter_true,eligible,
      List.filter_nil,List.reverse_nil]
    exact ⟨rfl,le_rfl,(ix.ranges i hi).1,(ix.ranges i hi).2,.nil _,ix.slots i hi⟩

theorem Indexed.price (ix : Indexed v G r) : banked G initial ≤ 200*a.size := by
  have e (i : ℕ) : Cuts.price v.forest (initial i) (G.ids i) = 200*(G.ids i).length := by
    simp [Cuts.price,left,ancestors,initial,past,future,eligible,before]
  simp only [banked,e,← Finset.mul_sum]
  exact Nat.mul_le_mul_left 200 ix.total

structure CalendarReady (v : Valid a L) (G : Scheme v.forest) (info : Info) : Prop where
  records : info.2.1 = a
  count : G.count = a.size
  items : ∀ i < G.count, ∀ j, j ∈ G.ids i ↔ proper a j ∧ (node a j).owner = i
  scheduled : Scheduled G initial info.1 info.2.2
  price : banked G initial ≤ 200*a.size

theorem assigned (v : Valid a L) (r : Groups) (dir : Directory a r) :
    let out := assign ((a,a.size,L,a.size+1),r)
    (∃ G : Scheme v.forest, CalendarReady v G out.1) ∧ out.2 ≤ 3+13*a.size := by
  obtain ⟨G,ix⟩ := dir.indexed v
  obtain ⟨_,_,pay⟩ := Columns.result (p := header) (x := r.1) (n := a.size) (c := 6)
    (0,0,0,0) (fun _ _ => le_rfl)
  exact ⟨⟨G,rfl,ix.count,ix.items,ix.calendar,ix.price⟩,pay⟩

theorem schedule_spec (v : Valid a L) :
    let out := schedule (a,L)
    (∃ G : Scheme v.forest, CalendarReady v G out.1) ∧ out.2 ≤ 100+163*a.size+22*L := by
  let f := fun r => assign ((a,a.size,L,a.size+1),r)
  let run := Cost.bind (events a a.size L (a.size+1)) f
  have out : schedule (a,L) = (run.1,1+(1+run.2+1)+1) := rfl
  obtain ⟨ok,pay⟩ := combine (z := events a a.size L (a.size+1)) (f := f)
    (p := Directory a) (r := fun i => ∃ G : Scheme v.forest, CalendarReady v G i)
    (events_spec v) (assigned v)
  rw [out]
  exact ⟨ok,by change 1+(1+run.2+1)+1 ≤ _; change run.2 ≤ _ at pay; omega⟩

end GMP.Panels.Cuts.Setup
