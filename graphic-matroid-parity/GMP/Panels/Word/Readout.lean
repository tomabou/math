import GMP.Panels.Word.Suffix

/-!
# Reporting the letters of an interval

The routine descends from the same persistent root for each requested
index. Every selected letter is appended to the output in order.
-/

namespace GMP.Panels.Rope

open GMP.Cost GMP.Graphic

variable {A B C : Store} {p q r u v : Ref} {h i j k : ℕ}
  {x y z a b : List ℕ}


def step (z : Focus) : Run Focus :=
  Cost.bind (locate z) fun e => ret (z.1,e.1)

theorem step_checked : Checked Bit step := by certify_cost [locate_checked]

def index (z : Focus) : Run (Store × ℕ) :=
  let e := Cost.loop (ht z.2.1) (fun _ => step) z
  ((e.1.1,adr e.1.2.1),e.2)

theorem index_checked : Checked Bit index := by
  have a := Checked.loop (n := fun z : Focus => ht z.2.1) (by certify_cost)
    (Checked.input (Move.snd (X := ℕ)) step_checked)
  have mv : Move Bit (fun z : Focus => (z.1,adr z.2.1)) := by certify_cost
  exact Checked.output a mv

theorem letter {d : Split} (hit : Descends A h d (x.drop i)) :
    ∃ a, Solid A h d.1.1 a ∧ d.1.2 < a.length ∧ a[d.1.2]? = x[i]? := by
  obtain ⟨a,b,c,s,lt,_,_,_,eq⟩ := hit
  have at0 := congrArg (fun l => l[0]?) eq
  simp only [List.getElem?_drop,add_zero] at at0
  rw [List.getElem?_append_left (by rw [List.length_append,List.length_drop]; omega),
      List.getElem?_append_left (by rw [List.length_drop]; omega),
      List.getElem?_drop,add_zero] at at0
  exact ⟨a,s,lt,at0.symm⟩

theorem seek (s : Solid A h p x) (lt : i < x.length) :
    let out := Cost.loop h (fun _ => step) (A,p,i)
    out.1.1 = A ∧ some (adr out.1.2.1) = x[i]? ∧ out.2 ≤ 1+24*h := by
  induction h generalizing p x i with
  | zero =>
    rw [s.unit] at lt ⊢
    obtain rfl : i = 0 := by simpa using lt
    exact ⟨rfl,rfl,le_rfl⟩
  | succ h ih =>
    obtain ⟨hit,fee⟩ := locate_spec s lt
    obtain ⟨a,tree,short,eq⟩ := letter hit
    obtain ⟨same,read,price⟩ := ih tree short
    rw [Spine.loop_front]
    simp only [step,Cost.bind,ret]
    refine ⟨same,read.trans eq,?_⟩
    simp only [Prod.mk.eta] at price
    omega

theorem index_spec (s : Root A p x) (lt : i < x.length) :
    (index (A,p,i)).1.1 = A ∧ some (index (A,p,i)).1.2 = x[i]? ∧
      (index (A,p,i)).2 ≤ 1+24*ht p :=
  seek (s.shape.full (by rw [s.size]; omega)) lt

end GMP.Panels.Rope

namespace GMP.Panels.Rope

open GMP.Cost GMP.Graphic

variable {A B C : Store} {p q r u v : Ref} {h i j k : ℕ}
  {x y z a b : List ℕ}


abbrev Slice := ℕ × ℕ × Ref
abbrev Collection := Slice × Store × Array ℕ

def item (v : ℕ × Collection) : Run Collection :=
  Cost.bind (Cost.add v.2.1.1 v.1) fun i =>
  Cost.bind (Cost.frame index ((v.2.1,v.2.2.2),v.2.2.1,v.2.1.2.2,i)) fun u =>
  let a := Cost.frame Cost.appendCell ((u.1.1,u.2.1),u.1.2,u.2.2)
  ((a.1.1.1,a.1.1.2,a.1.2),a.2)

theorem item_checked : Checked Bit item := by
  have add : Expr Bit (fun z : ℕ × Collection => Cost.add z.2.1.1 z.1) := by certify_cost
  have call : Move Bit (fun z : (ℕ × Collection) × ℕ =>
      ((z.1.2.1,z.1.2.2.2),z.1.2.2.1,z.1.2.1.2.2,z.2)) := by certify_cost
  have run := Checked.input call (Checked.frame index_checked)
  have mv : Move Bit (fun z : (Slice × Array ℕ) × Store × ℕ =>
      ((z.1.1,z.2.1),z.1.2,z.2.2)) := by certify_cost
  have use := Checked.input mv (Checked.frame (Checked.appendCell (.scalar (.index (F := Bit)))))
  exact Checked.bind add (Checked.pipe run (Checked.output use Move.assoc))

theorem item_eq (i : ℕ) (s : Slice) (A : Store) (a : Array ℕ) :
    item (i,s,A,a) =
      let r := index (A,s.2.2,s.1+i)
      ((s,r.1.1,a.push r.1.2),r.2+7) := by
  simp only [item,Cost.bind,Cost.add,Cost.frame,Cost.appendCell]
  exact Prod.ext rfl (by dsimp only; omega)

def collect (z : Slice × Store) : Run (Store × Array ℕ) :=
  Cost.bind (Cost.extend z 0 0) fun v =>
  let out := Cost.loop v.1.1.2.1 (fun i u => item (i,u)) (v.1.1,v.1.2,v.2)
  (out.1.2,out.2)

theorem collect_checked : Checked Bit collect := by
  have loop := Checked.loop (n := fun v : Collection => v.1.2.1)
    (by certify_cost) item_checked
  have mv : Move Bit (fun z : (Slice × Store) × Array ℕ => (z.1.1,z.1.2,z.2)) := by
    certify_cost
  exact .pipe (.extend .index (.lit .index 0) (.lit .index 0))
    (.output (.input mv loop) .snd)

end GMP.Panels.Rope

namespace GMP.Panels.Rope

open GMP.Cost GMP.Graphic

variable {A B C : Store} {p q r u v : Ref} {h i j k : ℕ}
  {x y z a b : List ℕ}


theorem thru (s : Root A p x) (k : ℕ) (ok : j ≤ (x.drop i).length) :
    let slice := (i,k,p)
    let out := Cost.loop j (fun m u => item (m,u)) (slice,A,#[])
    out.1.1 = slice ∧ out.1.2.1 = A ∧ out.1.2.2.toList = (x.drop i).take j ∧
      out.2 ≤ 1+(10+24*ht p)*j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have full := ih (Nat.le_of_succ_le ok)
    have lt : j < (x.drop i).length := ok
    have bound : i+j < x.length := by rw [List.length_drop] at lt; omega
    obtain ⟨same,eq,fee⟩ := index_spec s bound
    rw [List.getElem?_eq_getElem bound] at eq
    have val := Option.some.inj eq
    dsimp only at full ⊢
    let out := Cost.loop j (fun m u => item (m,u)) ((i,k,p),A,#[])
    have state : out.1 = ((i,k,p),A,out.1.2.2) := Prod.ext full.1 (Prod.ext full.2.1 rfl)
    rw [Cost.loop_succ]
    dsimp only
    rw [state]
    simp only [item_eq,same,val,Array.toList_push,out,full.2.2.1,
      List.take_succ_eq_append_getElem lt,List.getElem_drop,true_and]
    rw [Nat.mul_succ]
    omega

theorem collect_spec (s : Root A p x) (i : ℕ) :
    let out := collect ((i,x.length-i,p),A)
    out.1 = (A,(x.drop i).toArray) ∧ out.2 ≤ 3+(10+24*ht p)*(x.length-i) := by
  have size := (List.length_drop (l := x) (i := i))
  obtain ⟨_,same,vals,fee⟩ := thru s (x.length-i) (le_of_eq size.symm)
  rw [List.take_of_length_le (le_of_eq size)] at vals
  simp only [collect,Cost.bind,Cost.extend,Cost.alloc,Array.replicate_zero]
  exact ⟨Prod.ext same (by simpa using congrArg List.toArray vals),by omega⟩

end GMP.Panels.Rope
