import GMP.Time.Search.Roll

/-!
# Compiling a roll of labels into a path tape

One predecessor read and a scalar decision produce one fixed-size
command. The predecessor is read from the old guide. For a discovery
or a tip the command ignores it.
-/

namespace GMP.Search.Roll

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Routes

abbrev Build := (Plan × Array ℕ) × Array Cmd
abbrev Info := Plan × Array ℕ × Data

def push (w : Item × Build) : Run Build :=
  Cost.bind (Cost.read w.2.1.2 w.1.1 0) fun parent =>
  Cost.bind (Plan.emit (w.2.1.1,w.1.1,parent)) fun e =>
  Cost.frame Cost.appendCell (w.2.1,w.2.2,e)

theorem append_checked : Checked Bit (Cost.appendCell (Y := Cmd)) :=
  .appendCell (.scalar (.pair .index (.pair .index (.pair .index (.pair .index .index)))))

theorem push_checked : Checked Bit push := by certify_cost [append_checked,Plan.emit_checked]

def build := Each.run push blank

theorem build_checked : Checked Bit build :=
  Each.checked (.pair .index (.pair .index .bit)) push_checked _

def compile (w : Info) : Run ((Array ℕ × Data) × Paths.Queue) :=
  Cost.bind (Cost.extend w 0 ((0,0,0,0,0) : Cmd)) fun u =>
  Cost.bind (build (u.1.2.2,(u.1.1,u.1.2.1),u.2)) fun t =>
  Cost.bind (Cost.size t.2.2) fun N =>
  ret ((t.2.1.2,t.1),N,t.2.2)

theorem compile_checked : Checked Bit compile := by certify_cost [build_checked]

def command (d : Plan) (a : Array ℕ) (z : Item) := d.command z.1 (a[z.1]?.getD 0)

theorem push_spec (d : Plan) (a : Array ℕ) (b : Array Cmd) (z : Item) :
    (push (z,(d,a),b)).1 = ((d,a),b.push (command d a z)) ∧
    (push (z,(d,a),b)).2 ≤ 14 := by
  obtain ⟨value,cost⟩ := Plan.emit_spec d z.1 (a[z.1]?.getD 0)
  simp only [push,Cost.read,Cost.bind,Cost.frame,Cost.appendCell,value,command]
  exact ⟨trivial,by omega⟩

theorem all (d : Plan) (a : Array ℕ) (b : Array Cmd) (l : List Item) :
    let out := Each.applyAll push l ((d,a),b)
    out.1 = ((d,a),(b.toList ++ l.map (command d a)).toArray) ∧ out.2 ≤ 15*l.length := by
  induction l generalizing b with
  | nil => simp [Each.applyAll,ret]
  | cons z l ih =>
    obtain ⟨e,c⟩ := push_spec d a b z
    obtain ⟨f,r⟩ := ih (b.push (command d a z))
    simp only [Each.applyAll,Cost.bind,e,f,Array.toList_push,List.append_assoc,
      List.singleton_append,List.map_cons,List.length_cons]
    exact ⟨trivial,by omega⟩

theorem compile_spec (d : Plan) (a : Array ℕ) (r : Data) :
    (compile (d,a,r)).1 =
      ((a,r),r.size,(r.toList.map (command d a)).toArray) ∧
    (compile (d,a,r)).2 ≤ 10 + 18*r.size := by
  obtain ⟨e,c⟩ := all d a #[] r.toList
  rw [Array.length_toList] at c
  simp only [compile,Cost.extend,Cost.alloc,Cost.bind,Array.replicate_zero,
    build,Each.run_eq,e,List.nil_append,Cost.size,ret,List.size_toArray,
    List.length_map,Array.length_toList]
  exact ⟨trivial,by omega⟩

variable {n m : ℕ} {xs : List (Node n m)} {x : Node n m} {t w : State (Node n m) Bit}
  {d : Plan} {a : Array ℕ} {lev : Node n m → ℕ} {live : Node n m → Bool}

def instruction (t : State (Node n m) Bit) (d : Plan) (x : Node n m) :=
  d.command (num x) (num (t.parent x))

def queue (t : State (Node n m) Bit) (d : Plan) (xs : List (Node n m)) : Paths.Queue :=
  (xs.length,(xs.map (instruction t d)).toArray)

def Sources (t : State (Node n m) Bit) (d : Plan) (xs : List (Node n m)) (a : Array ℕ) :=
  ∀ x ∈ xs, d.grow = true ∨ num x = d.tip ∨ a[num x]?.getD 0 = num (t.parent x)

theorem Sources.compile (h : Sources t d xs a) (lev : Node n m → ℕ) (live : Node n m → Bool) :
    (Roll.compile (d,a,encode lev live xs)).1 = ((a,encode lev live xs),queue t d xs) ∧
    (Roll.compile (d,a,encode lev live xs)).2 ≤ 10 + 18*xs.length := by
  have eq : (encode lev live xs).toList.map (command d a) = xs.map (instruction t d) := by
    simp only [encode,List.toList_toArray,List.map_map]
    refine List.map_congr_left ?_
    intro x hx
    simp only [Function.comp_apply,command,mark,instruction,Plan.command]
    rcases h x hx with grow|tip|parent
    · simp [grow]
    · simp [tip]
    · rw [parent]; rfl
  obtain ⟨e,c⟩ := compile_spec d a (encode lev live xs)
  have size : (encode lev live xs).size = xs.length := by simp [encode]
  rw [eq,size] at e
  rw [size] at c
  exact ⟨e,c⟩

end GMP.Search.Roll
