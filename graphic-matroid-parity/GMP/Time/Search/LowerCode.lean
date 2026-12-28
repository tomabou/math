import GMP.Time.Search.Lower

/-!
# Constructing a lower roll by scalar tests

The zero tip identifier means that the discovery was ordinary.
-/

namespace GMP.Search.Roll.Lower

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Routes

abbrev Params := ℕ × ℕ × ℕ × ℕ

def create (w : Params) : Run Data :=
  Cost.bind (Cost.add w.1 1) fun k =>
  Cost.bind (Cost.extend (w,k) 1 (w.2.2.1,k,true)) fun r =>
  branch (Cost.eq r.1.1.2.2.2 0)
    (fun _ => ret r.2)
    (fun _ => Cost.bind (Cost.frame Cost.appendCell
        ((r.1.1.2.2.2,r.1.1.1),r.2,r.1.1.2.1,r.1.2,false)) fun u =>
      Cost.appendCell (u.2,u.1.1,u.1.2,false))

theorem item_checked : Checked Bit (Cost.appendCell (Y := Item)) :=
  .appendCell (.scalar (.pair .index (.pair .index .bit)))

theorem create_checked : Checked Bit create := by certify_cost [item_checked]

theorem create_spec (k y z tip : ℕ) :
    (create (k,y,z,tip)).1 = (if tip = 0 then #[(z,k+1,true)]
      else #[(z,k+1,true),(y,k+1,false),(tip,k,false)]) ∧
    (create (k,y,z,tip)).2 ≤ 18 := by
  by_cases e : tip = 0 <;>
    simp [create,Cost.bind,Cost.add,Cost.extend,Cost.alloc,branch,Cost.eq,e,ret,
      Cost.frame,Cost.appendCell]

variable {n m k : ℕ} {x y : Node n m} {t : State (Node n m) Bit}
  {A : UMP.PairMatrix Bit n m} {s : UMP.Selection m}

theorem create_actual (h : Physical.Discovery (config A s) t k x y) (both : Bool) :
    let c := config A s
    let d := growPlan A s t x y both
    let out := create (k,num y,num (c.mate y),d.tip)
    out.1 = encode (c.height (c.discover t k x y both)) (live c y) (labels c t x y both)
      ∧ out.2 ≤ 18 := by
  intro c d out
  refine ⟨?_,(create_spec ..).2⟩
  have ne := mate_ne h
  obtain ⟨_,nm⟩ := distinct h
  obtain ⟨a,b,l,r⟩ := heights h ne
  unfold out
  rw [(create_spec ..).1]
  cases both
  · simp [d,growPlan,Plan.tip,encode,mark,labels,live,c,a]
  · simp [d,growPlan,Plan.tip,encode,mark,labels,live,c,b,l,r,
      Ne.symm ne,nm,(positive _).ne']

theorem sources (A : UMP.PairMatrix Bit n m) (s : UMP.Selection m)
    (t : State (Node n m) Bit) (x y : Node n m) (both : Bool) (a : Array ℕ) :
    Sources t (growPlan A s t x y both) (labels (config A s) t x y both) a :=
  fun _ _ => .inl rfl

end GMP.Search.Roll.Lower
