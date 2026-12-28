import GMP.Panels.CutAllows

/-!
# Popping old ancestors and advancing newly eligible events

The two loop bodies have only scalar indices and references to
the existing arrays. Their exit flag is tested once per step.
-/

namespace GMP.Panels.Cuts

open GMP.Cost Dispatch Ancestry

/-- Event interval, terminal rank, and new height. -/
abbrev Facts := ℕ × ℕ × ℕ × ℕ
abbrev Bundle := (Facts × Clock) × Array CutAt × Slots
abbrev Stage (S : Type) := Bundle × Domain S

variable {S : Type} (q : Directory S)

def contains (z : CutAt × ℕ) : Run Bool :=
  Cost.bind (Cost.le z.1.start z.2) fun left =>
  Cost.bind (Cost.lt z.2 z.1.stop) fun right =>
  Cost.conj left right

def reject (z : Stage S × CutAt) : Run (Stage S × Bool) :=
  let t := frame (purge q) (z.1.1,z.1.2,z.2.start,z.2.stop)
  ((t.1,false),t.2)

def pop (z : ℕ × Stage S) : Run (Stage S × Bool) :=
  let p := z.2.1.1.1
  let u := z.2.1.1.2
  let rows := z.2.1.2
  branch (Cost.eq u.1 p.1) (fun _ => ret (z.2,true)) fun _ =>
  Cost.bind (Cost.sub u.1 1) fun top =>
  Cost.bind (Cost.read rows.2 top 0) fun i =>
  Cost.bind (Cost.read rows.1 i CutAt.blank) fun c =>
  branch (contains (c,p.2.2.1))
    (fun _ => ret (z.2,true))
    (fun _ => reject q ((((p,top,u.2),rows),z.2.2),c))

def post (z : ℕ × Stage S) : Run (Stage S × Bool) :=
  let p := z.2.1.1.1
  let u := z.2.1.1.2
  let rows := z.2.1.2
  branch (Cost.eq u.2 p.2.1) (fun _ => ret (z.2,true)) fun _ =>
  Cost.bind (Cost.read rows.2 u.2 0) fun i =>
  Cost.bind (Cost.read rows.1 i CutAt.blank) fun c =>
  branch (Cost.lt c.base p.2.2.2) (fun _ =>
    Cost.bind (Cost.add u.2 1) fun cursor =>
    branch (contains (c,p.2.2.1))
      (fun _ =>
        Cost.bind (Cost.add u.1 1) fun top =>
        let t := edit (((p,top,cursor),rows.1,z.2.2),rows.2) u.1 i
        (((((t.1.1.1,t.1.1.2.1,t.1.2),t.1.1.2.2)),false),t.2))
      (fun _ => reject q ((((p,u.1,cursor),rows),z.2.2),c)))
    (fun _ => ret (z.2,true))

theorem contains_expr : Expr Bit contains := by certify_cost

theorem reject_checked : Checked Bit (reject q) := by
  certify_cost [Checked.frame (W := Bundle) (purge_checked q)]

theorem pop_checked : Checked Bit (pop q) := by certify_cost [contains_expr,reject_checked q]
theorem post_checked : Checked Bit (post q) := by certify_cost [contains_expr,reject_checked q]

def events (z : Stage S) : Run (Stage S) :=
  Cost.bind (Cost.size z.1.2.2) fun m =>
  Cost.bind (Cost.add m 1) fun len =>
  Cost.bind (frame (finiteUntil (pop q)) (len,len,z)) fun p =>
  finiteUntil (post q) p

theorem events_checked : Checked Bit (events q) := by
  certify_cost [Checked.frame (W := ℕ) (Checked.finiteUntil (pop_checked q)),
    Checked.finiteUntil (post_checked q)]

theorem contains_eq (c : CutAt) (x : ℕ) : contains (c,x) = (decide (Within c x),5) := by
  by_cases e : Within c x
  · rw [decide_eq_true e]
    simp [contains,Cost.bind,Cost.le,Cost.lt,Cost.conj,e.1,e.2]
  · rw [decide_eq_false e]
    unfold Within at e
    by_cases h : c.start ≤ x
    · simp [contains,Cost.bind,Cost.le,Cost.lt,Cost.conj,h,show ¬ x < c.stop from fun t => e ⟨h,t⟩]
    · simp [contains,Cost.bind,Cost.le,Cost.lt,Cost.conj,h]

variable {F : Forest} {p : Facts} {s : Slots} {u : Clock} {a : Domain S} {i : ℕ}

def stage (F : Forest) (p : Facts) (u : Clock) (s : Slots) (a : Domain S) : Stage S :=
  (((p,u),F.records,s),a)

theorem pop_finished (F : Forest) (p : Facts) (u : Clock) (s : Slots) (a : Domain S)
    (j : ℕ) (empty : u.1 = p.1) :
    pop q (j,stage F p u s a) = ((stage F p u s a,true),2) := by
  simp [pop,stage,branch,Cost.eq,ret,empty]

theorem pop_stop (lo : p.1 < u.1) (atTop : s[u.1-1]? = some i)
    (proper : F.proper i) (on : Covers F i p.2.2.1) (a : Domain S) (j : ℕ) :
    pop q (j,stage F p u s a) = ((stage F p u s a,true),14) := by
  unfold Covers at on
  simp [pop,stage,branch,Cost.eq,Cost.bind,Cost.read,Cost.sub,lo.ne',atTop,
    F.stored _ proper,contains_eq,on,ret]

theorem pop_drop (lo : p.1 < u.1) (atTop : s[u.1-1]? = some i)
    (proper : F.proper i) (off : ¬ Covers F i p.2.2.1) (a : Domain S) (j : ℕ) :
    let t := purge q (a,(F.node i).start,(F.node i).stop)
    pop q (j,stage F p u s a) = ((stage F p (u.1-1,u.2) s t.1,false),t.2+14) := by
  unfold Covers at off
  simp [pop,stage,branch,Cost.eq,Cost.bind,Cost.read,Cost.sub,lo.ne',atTop,
    F.stored _ proper,contains_eq,off,reject,frame]
  omega

theorem post_finished (F : Forest) (p : Facts) (u : Clock) (s : Slots) (a : Domain S)
    (j : ℕ) (empty : u.2 = p.2.1) :
    post q (j,stage F p u s a) = ((stage F p u s a,true),2) := by
  simp [post,stage,branch,Cost.eq,ret,empty]

theorem post_stop (lt : u.2 < p.2.1) (next : s[u.2]? = some i)
    (proper : F.proper i) (later : ¬ (F.node i).base < p.2.2.2) (a : Domain S) (j : ℕ) :
    post q (j,stage F p u s a) = ((stage F p u s a,true),8) := by
  simp [post,stage,branch,Cost.eq,Cost.bind,Cost.read,lt.ne,next,F.stored _ proper,
    Cost.lt,later,ret]

theorem post_push (lt : u.2 < p.2.1) (next : s[u.2]? = some i)
    (proper : F.proper i) (now : (F.node i).base < p.2.2.2)
    (on : Covers F i p.2.2.1) (a : Domain S) (j : ℕ) :
    post q (j,stage F p u s a) =
      ((stage F p (u.1+1,u.2+1) (s.setIfInBounds u.1 i) a,false),19) := by
  unfold Covers at on
  simp [post,stage,branch,Cost.eq,Cost.bind,Cost.read,lt.ne,next,F.stored _ proper,
    Cost.lt,now,contains_eq,on,Cost.add,edit,Cost.write]

theorem post_drop (lt : u.2 < p.2.1) (next : s[u.2]? = some i)
    (proper : F.proper i) (now : (F.node i).base < p.2.2.2)
    (off : ¬ Covers F i p.2.2.1) (a : Domain S) (j : ℕ) :
    let t := purge q (a,(F.node i).start,(F.node i).stop)
    post q (j,stage F p u s a) = ((stage F p (u.1,u.2+1) s t.1,false),t.2+16) := by
  unfold Covers at off
  simp [post,stage,branch,Cost.eq,Cost.bind,Cost.read,lt.ne,next,F.stored _ proper,
    Cost.lt,now,contains_eq,off,Cost.add,reject,frame]
  omega

end GMP.Panels.Cuts
