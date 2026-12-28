import GMP.Time.Search.Side

/-!
# Reading frozen levels, eligibility and source bits

The predecessor of a pending entrance is a label at its actual
stored height. At inactive, unused addresses the price is zero.
-/

namespace GMP.Search.Frozen

open GMP.Graphic GMP.Cost Names Ordered.Input UMP.HI

def source (z : (Size × Rows) × ℕ) : Run Bool :=
  Cost.bind (Cost.mul 2 z.1.1.2) fun lo =>
  Cost.bind (Cost.add lo z.1.1.1) fun hi =>
  Cost.bind (Cost.lt lo z.2) fun a =>
  Cost.bind (Cost.le z.2 hi) fun b =>
  Cost.bind (Cost.conj a b) fun d =>
  Cost.bind (Cost.read z.1.2 z.2 Tree.blank) fun t =>
  Cost.conj d t.1

theorem source_checked : Expr Bit source := by certify_cost

def rootFlag (n m : ℕ) (r : Rows) (i : ℕ) :=
  decide (2*m < i) && decide (i ≤ 2*m+n) && (Tree.row r i).1

theorem source_eq (n m : ℕ) (r : Rows) (i : ℕ) :
    source (((n,m),r),i) = (rootFlag n m r i,13) := rfl

abbrev Info := (ℕ × ℕ × ℕ) × Tags.Table × Climb.Guide

def mark (z : Info) : Run (ℕ × Bool) :=
  let i := z.1.1
  let k := z.1.2.1
  let m := z.1.2.2
  Cost.bind (Cost.read z.2.1 i (Tags.Entry.idle false)) fun t =>
  branch (Cost.eq t.source 0)
    (fun _ => branch (ret t.known)
      (fun _ =>
        Cost.bind (Climb.Guide.look (z.2.2,i)) fun v =>
        Cost.bind (Cost.read z.2.1 v.2 (Tags.Entry.idle false)) fun a =>
        Cost.bind (Cost.mul 2 k) fun r =>
        Cost.bind (Cost.add r 1) fun e =>
        Cost.bind (Cost.sub e a.height) fun u =>
        ret (u,t.live))
      (fun _ =>
        Cost.bind (Cost.mul 2 m) fun bound =>
        branch (Cost.le i bound)
          (fun _ => Cost.bind (Cost.add k 1) fun r => ret (r,t.live))
          (fun _ => ret (0,t.live))))
    (fun _ => ret (t.height,t.live))

theorem mark_checked : Expr Bit mark := by certify_cost [Climb.Guide.look_checked]

def measure (i k m : ℕ) (p : Tags.Table) (g : Climb.Guide) :=
  let t := Tags.get p i
  if t.source = 0 then
    if t.known then (2*k+1)-(Tags.get p (g.upNum i)).height
    else if i ≤ 2*m then k+1 else 0
  else t.height

theorem mark_eq (i k m : ℕ) (p : Tags.Table) (g : Climb.Guide) :
    let z := mark ((i,k,m),p,g)
    z.1 = (measure i k m p g,(Tags.get p i).live) ∧ z.2 ≤ 20 := by
  have read (j : ℕ) : Cost.read p j (Tags.Entry.idle false) = (Tags.get p j,1) := rfl
  by_cases a : (Tags.get p i).source = 0
  · cases e : (Tags.get p i).known
    · by_cases lo : i ≤ 2*m <;> simp [mark,measure,Cost.bind,read,
        Cost.mul,Cost.eq,Cost.le,Cost.add,ret,branch,a,e,lo]
    simp [mark,measure,Cost.bind,read,Cost.mul,Cost.eq,Cost.add,Cost.sub,
      ret,branch,a,e,Climb.Guide.look_eq]
  simp [mark,measure,Cost.bind,read,Cost.eq,ret,branch,a]

variable {n m k : ℕ} {x : Node n m} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {r : Rows} {A : UMP.PairMatrix Bit n m}
  {t : State (Node n m) Bit} {p : Tags.Table} {g : Climb.Guide}

theorem rootFlag_iff (h : Tree.Chart G s r) (hs : UMP.Independent G.matrix s) (x : Node n m) :
    rootFlag n m r (num x) = true ↔ x ∈ (config G.matrix s).roots := by
  rcases x with ⟨i,b⟩|z|⟨i,b⟩
  · simp [rootFlag,num,(Tree.inputId_bounds (i,b)).2.not_gt,config,Reverse.setup]
  · obtain ⟨lo,hi⟩ := Tree.rootId_bounds m z
    by_cases a : h.c z = z
    · simp [rootFlag,num,lo,hi,h.root _ a,config,Reverse.setup,Roots.chart_active h hs,a]
    simp [rootFlag,num,lo,hi,h.inactive _ a,Tree.blank,config,Reverse.setup,Roots.chart_active h hs,a]
  have out : ¬ aux n m i.val b ≤ 2*m+n := by unfold aux; omega
  simp [rootFlag,num,out,config,Reverse.setup]

theorem measure_eq (ok : valid A s t) (v : Tags.Stores p (config A s) t) (h : g.Models t)
    (x : Node n m) :
    measure (num x) k m p g = ((config A s).frozen t k |>.level x).toNat := by
  let c := config A s
  have e := Tags.labeled_iff (z := x) (c := c) ok.2.2.1
  change measure _ _ _ _ _ = (Model.Status.price k (c.status t x)).toNat
  unfold measure
  change Tags.Stores p c t at v
  rw [v.reads]
  cases l : t.labeled x
  · have zero := not_ne_iff.mp (mt e.mp (show t.labeled x ≠ true by simp [l]))
    simp only [zero,ite_true,Tags.data_known,Config.status,l,Bool.false_eq_true,ite_false]
    cases y : t.known x
    · simp [c,input_iff,Model.Status.price]; split <;> simp
    have bank : c.Bank := Reverse.setup_bank (Nat.le_add_right _ _)
    have lab : t.labeled (t.parent x) = true := (bank.beforeChart.core _ (Change.ready ok)).ord.pred _ y
    rw [h.parent_eq,Climb.up,ok.2.2.1.tracked.names.waiting _ l,v.reads,Tags.data_height lab]
    simp [Model.Status.price]; omega
  simp only [ite_eq_right (e.mpr l),Tags.data_height l,Config.status,l,ite_true,Model.Status.price]
  simp

end GMP.Search.Frozen
