import GMP.Panels.Word.Suffix
import GMP.Panels.Word.Directed

/-!
# A scalar compiler for the path tape

Loading a gate costs three predecessor lookups. The predecessor
words are represented by roots in one append-only store. A suffix
extraction, a reversal and a concatenation implement the ordered
three-argument rule with logarithmic overhead.
-/

namespace GMP.Panels.Rope

open GMP.Cost GMP.Graphic

variable {A B C : Store} {p q r u v : Ref} {h i j k : ℕ}
  {x y z a b : List ℕ}

open GMP.Search.Routes GMP.Shell


def finish (z : Ref × Result) : Run Result :=
  Cost.bind (reverseRef z.2.2) fun r => join (z.2.1,z.1,r)

theorem finish_checked : Checked Bit finish := by certify_cost [reverse_checked,join_checked]

def assemble (z : Store × Row) : Run Result :=
  Cost.bind (Cost.frame strip (z.2.1,z.1,z.2.2.1,len z.2.2.2)) finish

theorem assemble_checked : Checked Bit assemble := by
  certify_cost [strip_checked,finish_checked]

theorem assemble_spec (l : Root A p x) (m : Root A q y) (r : Root A u z)
    {N : ℕ} (sx : x.length ≤ N) (sy : y.length ≤ N) :
    let out := assemble (A,p,q,u)
    Extends A out.1.1 ∧ Root out.1.1 out.1.2 (graft x y z) ∧
      out.2 ≤ 50+243*Nat.log 2 N := by
  obtain ⟨ext,tree,price⟩ := strip_spec m z.length
  obtain ⟨more,result,fee⟩ := join_spec (l.lift ext) tree.reverse
  have px := l.depth sx
  have py := m.depth sy
  have sz : ((y.drop z.length).reverse).length ≤ N := by
    rw [List.length_reverse,List.length_drop]
    omega
  have pz := tree.reverse.depth sz
  simp only [assemble,Cost.bind,Cost.frame,finish,r.size,reverse_eq]
  exact ⟨ext.trans more,result,by omega⟩

end GMP.Panels.Rope

namespace GMP.Panels.Rope

open GMP.Cost GMP.Graphic

variable {A B C : Store} {p q r u v : Ref} {h i j k : ℕ}
  {x y z a b : List ℕ}

open GMP.Search.Routes GMP.Shell


abbrev Table := Array Ref
abbrev File := Store × Table

def refAt (m : ℕ) (t : Table) (i : ℕ) : Ref :=
  if i = 0 then nil
  else if i ≤ m then leaf (i-1) else t[i-(m+1)]?.getD nil

def get (z : (ℕ × Table) × ℕ) : Run Ref :=
  let i := z.2
  let m := z.1.1
  branch (Cost.eq i 0) (fun _ => ret nil)
    (fun _ => branch (Cost.le i m)
      (fun _ => Cost.bind (Cost.sub i 1) fun j => ret (leaf j))
      (fun _ => Cost.bind (Cost.add m 1) fun bound =>
        Cost.bind (Cost.sub i bound) fun k => Cost.read z.1.2 k nil))

theorem get_checked : Expr Bit get := by
  unfold get leaf
  certify_cost

theorem get_spec (m : ℕ) (t : Table) (i : ℕ) :
    (get ((m,t),i)).1 = refAt m t i ∧ (get ((m,t),i)).2 ≤ 9 := by
  by_cases e : i = 0 <;> by_cases b : i ≤ m <;>
    simp only [get,refAt,Cost.eq,Cost.le,Cost.add,Cost.sub,Cost.read,Cost.branch,
      Cost.bind,ret,decide_eq_true_eq] <;> split_ifs <;> exact ⟨rfl,by exact of_decide_eq_true rfl⟩

def Complete (A : Store) (t : Table) (m k : ℕ) (W : Words) :=
  t.size = k ∧ ∀ i < m+1+k, Root A (refAt m t i) (W i)

theorem empty {N m : ℕ} {B : Book} {W : Words} (txt : Text m N B W) :
    Complete #[] #[] m 0 W := by
  refine ⟨rfl,?_⟩
  intro i hi
  by_cases z : i = 0
  · subst i
    rw [txt.empty,refAt,ite_eq_left rfl]
    exact Root.nil _
  let p : Fin m := ⟨i-1,by omega⟩
  have e : p.val+1 = i := Nat.sub_add_cancel (by omega)
  rw [refAt,ite_eq_right z,ite_eq_left (by omega),← e,txt.label]
  exact Root.leaf _ _

end GMP.Panels.Rope

namespace GMP.Panels.Rope

open GMP.Cost GMP.Graphic

variable {A B C : Store} {p q r u v : Ref} {h i j k : ℕ}
  {x y z a b : List ℕ}

open GMP.Search.Routes GMP.Shell


variable {m : ℕ} {t : Table} {W : Words}

theorem Complete.push (d : Complete A t m k W) (grow : Extends A B)
    (s : Root B p (W (m+1+k))) :
    Complete B (t.push p) m (k+1) W := by
  refine ⟨by rw [Array.size_push,d.1],?_⟩
  intro i hi
  rcases lt_or_eq_of_le (show i ≤ m+1+k by omega) with old|eq
  · have e : refAt m (t.push p) i = refAt m t i := by
      unfold refAt
      split
      · rfl
      split
      · rfl
      rw [Array.getElem?_push,d.1,ite_eq_right (by omega)]
    rw [e]
    exact (d.2 _ old).lift grow
  subst i
  rw [refAt,ite_eq_right (by omega),ite_eq_right (by omega),Array.getElem?_push,
    d.1,ite_eq_left (by omega)]
  exact s

def targets (m : ℕ) (t : Table) (g : Gate) : Row :=
  (refAt m t g.1,refAt m t g.2.1,refAt m t g.2.2)

def operands (z : (ℕ × Table) × Gate) : Run Row :=
  Cost.bind (get (z.1,z.2.1)) fun p =>
  Cost.bind (get (z.1,z.2.2.1)) fun q =>
  Cost.bind (get (z.1,z.2.2.2)) fun r => ret (p,q,r)

theorem operands_checked : Expr Bit operands := by certify_cost [get_checked]

theorem operands_spec (m : ℕ) (t : Table) (g : Gate) :
    (operands ((m,t),g)).1 = targets m t g ∧ (operands ((m,t),g)).2 ≤ 30 := by
  obtain ⟨a,c⟩ := get_spec m t g.1
  obtain ⟨b,d⟩ := get_spec m t g.2.1
  obtain ⟨e,f⟩ := get_spec m t g.2.2
  simp only [operands,Cost.bind,ret,a,b,e,targets,true_and]
  omega

end GMP.Panels.Rope

namespace GMP.Panels.Rope

open GMP.Cost GMP.Graphic

variable {A B C : Store} {p q r u v : Ref} {h i j k : ℕ}
  {x y z a b : List ℕ}

open GMP.Search.Routes GMP.Shell


abbrev Session := Book × File

def append (z : (Book × Table) × Result) : Run Session :=
  let r := Cost.frame Cost.appendCell ((z.1.1,z.2.1),z.1.2,z.2.2)
  ((r.1.1.1,r.1.1.2,r.1.2),r.2)

theorem appendRef_checked : Checked Bit (Cost.appendCell (Y := Ref)) :=
  .appendCell (.scalar (by certify_cost))

theorem appendRecord_checked : Checked Bit append := by
  have mv : Move Bit (fun z : (Book × Table) × Result =>
      ((z.1.1,z.2.1),z.1.2,z.2.2)) := by certify_cost
  have call := Checked.input mv (Checked.frame appendRef_checked)
  exact Checked.output call .assoc

def addGate (z : Session × Row) : Run Session :=
  Cost.bind (Cost.frame assemble ((z.1.1,z.1.2.2),z.1.2.1,z.2)) append

theorem addGate_checked : Checked Bit addGate := by
  certify_cost [assemble_checked,appendRecord_checked]

def record (z : ℕ × Session) : Run Session :=
  Cost.bind (Cost.read z.2.1.gates z.1 ((0,0,0) : Gate)) fun g =>
  Cost.bind (operands ((z.2.1.labels,z.2.2.2),g)) fun s =>
  addGate (z.2,s)

theorem record_checked : Checked Bit record := by
  certify_cost [operands_checked,addGate_checked]

theorem append_eq (b : Book) (t : Table) (A : Store) (p : Ref) :
    append ((b,t),A,p) = ((b,A,t.push p),4) := rfl

theorem addGate_eq (b : Book) (t : Table) (A : Store) (r : Row) :
    addGate ((b,A,t),r) =
      let u := assemble (A,r)
      ((b,u.1.1,t.push u.1.2),u.2+5) := rfl

end GMP.Panels.Rope

namespace GMP.Panels.Rope

open GMP.Cost GMP.Graphic

variable {A B C : Store} {p q r u v : Ref} {h i j k : ℕ}
  {x y z a b : List ℕ}

open GMP.Search.Routes GMP.Shell


variable {m N : ℕ} {t : Table} {W : Words} {d : Book} {V : ℕ → UMP.Selection m}

theorem record_spec (ok : d.Good V) (txt : Text m N d W)
    (old : Complete A t m k W) (lt : k < d.used) :
    let out := record (k,d,A,t)
    out.1.1 = d ∧ Complete out.1.2.1 out.1.2.2 m (k+1) W ∧
      out.2 ≤ 88 + 243*Nat.log 2 N := by
  let g := Tape.gate d.gates k
  have early : Tape.earlier (m+1+k) g := ok.valid.acyclic _ (lt.trans_le ok.space)
  have over : m+1+k ≤ d.next := by rw [Book.next,ok.labels]; omega
  obtain ⟨ext,built,fee⟩ := assemble_spec
    (old.2 _ early.1) (old.2 _ early.2.1) (old.2 _ early.2.2)
    (txt.bound _ (early.1.trans_le over)) (txt.bound _ (early.2.1.trans_le over))
  have hi := txt.gate _ lt
  change W (m+1+k) = graft (W g.1) (W g.2.1) (W g.2.2) at hi
  rw [← hi] at built
  have grown := old.push ext built
  obtain ⟨args,cost⟩ := operands_spec m t g
  change (operands ((m,t),Tape.gate d.gates k)).1 = _ at args
  simp only [record,Cost.bind,Cost.read,ok.labels]
  unfold Tape.gate at args
  rw [args]
  simp only [addGate_eq]
  exact ⟨trivial,grown,by unfold g Tape.gate targets at *; omega⟩

end GMP.Panels.Rope

namespace GMP.Panels.Rope

open GMP.Cost GMP.Graphic

variable {A B C : Store} {p q r u v : Ref} {h i j k : ℕ}
  {x y z a b : List ℕ}

open GMP.Search.Routes GMP.Shell


def fillTable (z : Session) : Run Session :=
  Cost.loop z.1.used (fun i t => record (i,t)) z

theorem fillTable_checked : Checked Bit fillTable :=
  .loop (n := fun x : Session => x.1.used) (by certify_cost) record_checked

def compile (b : Book) : Run Session :=
  Cost.bind (Cost.extend b 0 ((nil,nil,nil) : Row)) fun u =>
  Cost.bind (Cost.extend u 0 nil) fun v =>
  fillTable (v.1.1,v.1.2,v.2)

theorem compile_checked : Checked Bit compile := by certify_cost [fillTable_checked]

variable {m N : ℕ} {W : Words} {d : Book} {V : ℕ → UMP.Selection m}

theorem tapePrefix (ok : d.Good V) (txt : Text m N d W) (le : k ≤ d.used) :
    let out := Cost.loop k (fun i t => record (i,t)) (d,#[],#[])
    out.1.1 = d ∧ Complete out.1.2.1 out.1.2.2 m k W ∧
      out.2 ≤ 1+(90+243*Nat.log 2 N)*k := by
  induction k with
  | zero => exact ⟨rfl,empty txt,by simp⟩
  | succ k ih =>
    obtain ⟨same,old,fee⟩ := ih (Nat.le_of_succ_le le)
    let out := Cost.loop k (fun i t => record (i,t)) (d,#[],#[])
    have eq : out.1 = (d,out.1.2.1,out.1.2.2) := Prod.ext same rfl
    obtain ⟨kept,good,cost⟩ := record_spec ok txt old le
    rw [Cost.loop_succ]
    dsimp only
    rw [eq,Nat.mul_succ]
    exact ⟨kept,good,by unfold out; omega⟩

theorem compile_spec (ok : d.Good V) (txt : Text m N d W) :
    let out := compile d
    out.1.1 = d ∧ Complete out.1.2.1 out.1.2.2 m d.used W ∧
      out.2 ≤ 5+(90+243*Nat.log 2 N)*d.used := by
  obtain ⟨kept,good,cost⟩ := tapePrefix ok txt le_rfl
  simp only [compile,Cost.bind,Cost.extend,Cost.alloc,Array.replicate_zero,fillTable]
  exact ⟨kept,good,by omega⟩

end GMP.Panels.Rope
