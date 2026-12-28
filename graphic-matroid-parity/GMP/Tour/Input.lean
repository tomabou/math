import GMP.Tour.Chart
import GMP.Tour.Initial

/-!
# Reading the fixed token data from the graph and chart
-/

namespace GMP.Tour

open GMP.Cost GMP.Reduction.ArrayCode

def chartOn (a : Array Tree.Row) (j : ℕ) := (Tree.row a (j+1)).1

def homeOf (d : GMP.Input) (four V t : ℕ) :=
  if t < V then t else
    let i := t-V
    if i < four then load d.2 i else
      if (i-four)%2 = 0 then (i-four)/2 else d.1

def readHome (d : GMP.Input) (four V t : ℕ) :=
  branch (Cost.lt t V) (fun _ => ret t) (fun _ =>
    Cost.bind (Cost.sub t V) fun i =>
    branch (Cost.lt i four) (fun _ => Cost.read d.2 i 0) (fun _ =>
      Cost.bind (Cost.sub i four) fun r =>
      Cost.bind (Cost.mod r 2) fun bit =>
      branch (Cost.eq bit 0) (fun _ => Cost.div r 2) (fun _ => ret d.1)))

def readPartner (a : Array Tree.Row) (V t : ℕ) :=
  branch (Cost.lt t V) (fun _ => ret t) (fun _ =>
    Cost.bind (Cost.sub t V) fun i =>
    Cost.bind (Cost.div i 2) fun j =>
    Cost.bind (Cost.add j 1) fun e =>
    Cost.bind (Cost.read a e (false,0,0)) fun row =>
    branch (ret row.1) (fun _ =>
      Cost.bind (Cost.mod i 2) fun bit =>
      branch (Cost.eq bit 0) (fun _ => Cost.add t 1) (fun _ => Cost.sub t 1))
      (fun _ => ret t))

theorem readsHome {F : Type} [Field F] [DecidableEq F] :
    ReadDigit F (fun z : GMP.Input × ℕ × ℕ => readHome z.1 z.2.1 z.2.2) := by
  dsimp only [ReadDigit]
  certify_cost

theorem readsPartner {F : Type} [Field F] [DecidableEq F] :
    ReadDigit F (fun z : Array Tree.Row × ℕ => readPartner z.1 z.2) := by
  dsimp only [ReadDigit]
  certify_cost

theorem readHome_spec (d : GMP.Input) (four V t : ℕ) :
    (readHome d four V t).1 = homeOf d four V t ∧ (readHome d four V t).2 ≤ 13 := by
  by_cases vt : t < V
  · simp [readHome,branch,Cost.lt,vt,ret,homeOf]
  by_cases edge : t-V < four
  · simp [readHome,branch,Cost.lt,vt,edge,Cost.bind,Cost.read,Cost.sub,homeOf,load]
  by_cases bit : (t-V-four)%2 = 0 <;>
    simp [readHome,branch,Cost.lt,vt,edge,Cost.bind,Cost.sub,Cost.mod,Cost.div,Cost.eq,bit,
      homeOf,ret]

theorem readPartner_spec (a : Array Tree.Row) (V t : ℕ) :
    (readPartner a V t).1 = partner V (chartOn a) t ∧ (readPartner a V t).2 ≤ 16 := by
  have rd (j : ℕ) : Cost.read a (j+1) (false,0,0) = (Tree.row a (j+1),1) := rfl
  by_cases vt : t < V
  · simp [readPartner,branch,Cost.lt,vt,ret,partner]
  have live : (Tree.row a ((t-V)/2+1)).1 = chartOn a ((t-V)/2) := rfl
  cases h : chartOn a ((t-V)/2) <;> by_cases bit : (t-V)%2 = 0 <;>
    simp [readPartner,branch,Cost.lt,vt,ret,Cost.bind,Cost.sub,Cost.div,Cost.add,rd,live,h,
      Cost.mod,Cost.eq,bit,partner,twin] <;> omega

variable {n m : ℕ} {G : Instance (Fin n) (Fin m)} {s : Finset (Fin m)}
    {rows : Array Tree.Row}

def home (G : Instance (Fin n) (Fin m)) := homeOf (GMP.encode G) (4*m) (n+1)

theorem home_input (G : Instance (Fin n) (Fin m)) (e : Tree.Edge m) :
    home G (arc (n+1) (Tree.slot e) false) = (G.edge e).1.val ∧
    home G (arc (n+1) (Tree.slot e) true) = (G.edge e).2.val := by
  have edges := Tree.slot_read (s := ∅) G e
  rw [edgeAt_eq] at edges
  have first : load (GMP.encode G).2 (2*Tree.slot e) = (G.edge e).1.val :=
    congrArg (fun z => z.1.1) edges
  have last : load (GMP.encode G).2 (2*Tree.slot e+1) = (G.edge e).2.val :=
    congrArg (fun z => z.1.2) edges
  have lt := Tree.slot_lt e
  have odd : arc (n+1) (Tree.slot e) true-(n+1) = 2*Tree.slot e+1 := by simp [arc]; omega
  have even : arc (n+1) (Tree.slot e) false-(n+1) = 2*Tree.slot e := by simp [arc]
  unfold home homeOf
  rw [ite_eq_right (not_lt_of_ge (arc_le _ _ _)),ite_eq_right (not_lt_of_ge (arc_le _ _ _))]
  simp only [even,odd,ite_eq_left (show 2*Tree.slot e < 4*m by omega),
    ite_eq_left (show 2*Tree.slot e+1 < 4*m by omega),first,last,and_self]

theorem home_completion (G : Instance (Fin n) (Fin m)) (v : Fin n) :
    home G (arc (n+1) (rootSlot m v) false) = v.val ∧
    home G (arc (n+1) (rootSlot m v) true) = n := by
  have left : arc (n+1) (rootSlot m v) false-(n+1) = 4*m+2*v.val := by
    simp [arc,rootSlot]; omega
  have right : arc (n+1) (rootSlot m v) true-(n+1) = 4*m+(2*v.val+1) := by
    simp [arc,rootSlot]; omega
  unfold home homeOf
  rw [ite_eq_right (not_lt_of_ge (arc_le _ _ _)),ite_eq_right (not_lt_of_ge (arc_le _ _ _))]
  simp [left,right]
  rfl

theorem embedded (h : Tree.Chart G s rows) : Embedded G s h.c (home G) (chartOn rows) := by
  refine ⟨fun _ lt => ite_eq_left lt,fun e => (home_input G e).1,fun e => (home_input G e).2,
    ?_,fun v => (home_completion G v).1,fun v => (home_completion G v).2,?_⟩
  · intro e
    unfold chartOn
    rw [Tree.slot_eq]
    by_cases mem : e ∈ Instance.positions s
    · simp [h.selected e mem,mem]
    simp [h.other e mem,mem]
  intro v
  have index : rootSlot m v+1 = Tree.rootId m v := rfl
  rw [chartOn,index]
  by_cases fix : h.c v = v
  · simp [h.root _ fix,fix]
  simp [h.inactive _ fix,fix,Tree.blank]

end GMP.Tour
