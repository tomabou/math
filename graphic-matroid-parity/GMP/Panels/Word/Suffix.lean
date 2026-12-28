import GMP.Panels.Word.Rope

/-!
# Extracting suffixes in logarithmic time

The descending pass selects a letter by position. Each return frame
contains the remaining right siblings. The growth in height of the
already assembled suffix pays for the traversal on the current level.
-/

namespace GMP.Panels.Rope

open GMP.Cost GMP.Graphic

variable {A B C : Store} {p q r u v : Ref} {h i j k : ℕ}
  {x y z a b : List ℕ}


abbrev Cursor := Ref × ℕ
abbrev Split := Cursor × Span

def choose (w : Row × ℕ) : Run Split :=
  let l := w.1.1
  let m := w.1.2.1
  let r := w.1.2.2
  branch (Cost.lt w.2 (len l))
    (fun _ => ret ((l,w.2),m,r))
    (fun _ => Cost.bind (Cost.sub w.2 (len l)) fun i =>
      branch (Cost.lt i (len m))
        (fun _ => ret ((m,i),nil,r))
        (fun _ => Cost.bind (Cost.sub i (len m)) fun j => ret ((r,j),nil,nil)))

theorem choose_checked : Expr Bit choose := by certify_cost

def selected (r : Row) (i : ℕ) : Split :=
  if i < len r.1 then ((r.1,i),r.2)
  else if i-len r.1 < len r.2.1 then ((r.2.1,i-len r.1),nil,r.2.2)
  else ((r.2.2,i-len r.1-len r.2.1),nil,nil)

theorem choose_spec (r : Row) (i : ℕ) :
    (choose (r,i)).1 = selected r i ∧ (choose (r,i)).2 ≤ 8 := by
  by_cases f : i < len r.1 <;> by_cases s : i-len r.1 < len r.2.1 <;>
    simp [choose,Cost.branch,Cost.lt,Cost.sub,Cost.bind,ret,selected,f,s]

def Descends (A : Store) (h : ℕ) (d : Split) (x : List ℕ) :=
  ∃ a b c, Solid A h d.1.1 a ∧ d.1.2 < a.length ∧
    Maybe A h d.2.1 b ∧ Maybe A h d.2.2 c ∧ (len d.2.2 = 0 → len d.2.1 = 0) ∧
    x = a.drop d.1.2 ++ b ++ c

end GMP.Panels.Rope

namespace GMP.Panels.Rope

open GMP.Cost GMP.Graphic

variable {A B C : Store} {p q r u v : Ref} {h i j k : ℕ}
  {x y z a b : List ℕ}


private theorem after (h : x.length ≤ i) : (x++y).drop i = y.drop (i-x.length) := by
  rw [List.drop_append,List.drop_eq_nil_of_le h,List.nil_append]

theorem selection (s : Solid A (h+1) p x) (lt : i < x.length) :
    Descends A h (selected (kids A p) i) (x.drop i) := by
  obtain ⟨l,m,r,a,b,c,row,rfl,left,mid,right⟩ := s.children
  rw [row,selected]
  simp only [left.size,mid.size]
  rw [List.length_append,List.length_append] at lt
  split
  · next lhs =>
    refine ⟨a,b,c,left,lhs,mid,.inr right,fun e => (right.positive.ne' e).elim,?_⟩
    rw [List.drop_append_of_le_length (by rw [List.length_append]; omega),
      List.drop_append_of_le_length lhs.le]
  next first =>
    rw [List.append_assoc,after (le_of_not_gt first)]
    split
    · next mm =>
      have nz : len m ≠ 0 := by rw [mid.size]; omega
      refine ⟨b,[],c,mid.full nz,mm,Maybe.nil ..,.inr right,fun _ => rfl,?_⟩
      rw [List.drop_append_of_le_length mm.le,List.append_nil]
    next rr =>
      refine ⟨c,[],[],right,by dsimp; omega,Maybe.nil ..,Maybe.nil ..,fun _ => rfl,?_⟩
      rw [after (le_of_not_gt rr),List.append_nil,List.append_nil]

def locate (z : Store × Cursor) : Run Split :=
  Cost.bind (fork (z.1,z.2.1)) fun row => choose (row,z.2.2)

theorem locate_checked : Expr Bit locate := by certify_cost [fork_checked,choose_checked]

theorem locate_spec (s : Solid A (h+1) p x) (lt : i < x.length) :
    Descends A h (locate (A,p,i)).1 (x.drop i) ∧ (locate (A,p,i)).2 ≤ 21 := by
  obtain ⟨eq,fee⟩ := fork_spec A p
  obtain ⟨rule,price⟩ := choose_spec (kids A p) i
  simp only [locate,Cost.bind,eq,rule]
  exact ⟨selection s lt,by omega⟩

end GMP.Panels.Rope

namespace GMP.Panels.Rope

open GMP.Cost GMP.Graphic

variable {A B C : Store} {p q r u v : Ref} {h i j k : ℕ}
  {x y z a b : List ℕ}


abbrev Result := Store × Ref

def fill (z : Ref × Pair) : Run Result :=
  Cost.bind (Cost.frame carrying z) fun e =>
  make (e.2.1,e.2.2.1,e.2.2.2,e.1)

theorem fill_checked : Checked Bit fill := by certify_cost [carry_checked,make_checked]

theorem fill_spec (s : Solid A i p x) (l : Solid A h q y) (r : Solid A h u z) (le : i ≤ h) :
    let out := fill (u,A,p,q)
    Extends A out.1.1 ∧ Solid out.1.1 (h+1) out.1.2 (x++y++z) ∧
      out.2 ≤ 21+59*(h-i) := by
  obtain ⟨ext,⟨a,b,eq,left,mid⟩,fee⟩ := carrying_spec s l le
  have tree := linked left mid (r.lift ext)
  rw [← eq] at tree
  simp only [fill,Cost.bind,Cost.frame,make_eq]
  exact ⟨ext.trans (.push _ _),tree,by omega⟩

def combine (z : Span × Result) : Run Result :=
  branch (Cost.eq (len z.1.2) 0)
    (fun _ => ret z.2)
    (fun _ => branch (Cost.eq (len z.1.1) 0)
      (fun _ => weld (z.2.1,z.2.2,z.1.2))
      (fun _ => fill (z.1.2,z.2.1,z.2.2,z.1.1)))

theorem combine_checked : Checked Bit combine := by certify_cost [weld_checked,fill_checked]

end GMP.Panels.Rope

namespace GMP.Panels.Rope

open GMP.Cost GMP.Graphic

variable {A B C : Store} {p q r u v : Ref} {h i j k : ℕ}
  {x y z a b : List ℕ}


theorem combine_spec (s : Solid A i p x) (m : Maybe A h q y) (r : Maybe A h u z)
    (ordered : len u = 0 → len q = 0) (le : i ≤ h) :
    let out := combine ((q,u),A,p)
    Extends A out.1.1 ∧ Solid out.1.1 (ht out.1.2) out.1.2 (x++y++z) ∧
      ht out.1.2 ≤ h+1 ∧ out.2 + 59*i ≤ 27 + 59*ht out.1.2 := by
  by_cases e : len u = 0
  · simp only [combine,Cost.branch,Cost.eq,ret,e,decide_true,ite_true,
      m.empty (ordered e),r.empty e,List.append_nil,s.height]
    exact ⟨.refl _,s,by omega,by omega⟩
  have right := r.full e
  by_cases f : len q = 0
  · simp only [combine,Cost.branch,Cost.eq,decide_eq_true_eq,ite_eq_right e,ite_eq_left f,
      m.empty f,List.append_nil]
    obtain ⟨ext,tree,fee⟩ := weld_spec s right le
    have low := tree.low
    exact ⟨ext,tree.tree,tree.high,by omega⟩
  simp only [combine,Cost.branch,Cost.eq,decide_eq_true_eq,ite_eq_right e,ite_eq_right f]
  obtain ⟨ext,tree,fee⟩ := fill_spec s (m.full f) right le
  rw [tree.height]
  exact ⟨ext,tree,le_rfl,by omega⟩

end GMP.Panels.Rope

namespace GMP.Panels.Rope

open GMP.Cost GMP.Graphic

variable {A B C : Store} {p q r u v : Ref} {h i j k : ℕ}
  {x y z a b : List ℕ}


abbrev Focus := Store × Cursor

def down (z : Focus) : Run (Focus × Span) :=
  Cost.bind (locate z) fun e => ret ((z.1,e.1),e.2)

theorem down_checked : Checked Bit down := by certify_cost [locate_checked]

def base (z : Focus) : Run Result := ret (z.1,z.2.1)

theorem base_checked : Checked Bit base := by certify_cost

def suffix (z : Focus) : Run Result :=
  Spine.apply (nil,nil) down base combine (ht z.2.1,z)

theorem suffix_checked : Checked Bit suffix := by
  have mv : Move Bit (fun z : Focus => (ht z.2.1,z)) := by certify_cost
  have ok := Spine.checked (nil,nil) down base combine (by certify_cost)
    down_checked base_checked combine_checked
  have proof := Checked.input mv ok
  exact proof

def tailRun := Spine.recursor down base combine

theorem tail_spec (s : Solid A h p x) (lt : i < x.length) :
    let out := tailRun h (A,p,i)
    Extends A out.1.1 ∧ Solid out.1.1 (ht out.1.2) out.1.2 (x.drop i) ∧
      ht out.1.2 ≤ h ∧ out.2 ≤ 51*h + 59*ht out.1.2 := by
  induction h generalizing A p x i with
  | zero =>
    rw [s.unit] at lt
    have eq : i = 0 := by simpa using lt
    rw [eq,List.drop_zero,tailRun,Spine.recursor,base,ret]
    simp only [s.height]
    exact ⟨.refl _,s,le_rfl,le_rfl⟩
  | succ h ih =>
    obtain ⟨⟨a,b,c,t,idx,mid,right,ord,eq⟩,price⟩ := locate_spec s lt
    obtain ⟨ext,sub,dep,fee⟩ := ih t idx
    obtain ⟨grow,out,high,cost⟩ := combine_spec sub (mid.lift ext) (right.lift ext) ord dep
    rw [tailRun,Spine.recursor]
    simp only [Cost.bind,down,ret,eq]
    refine ⟨ext.trans grow,out,high,?_⟩
    simp only [tailRun,Prod.mk.eta] at fee cost
    omega

theorem suffix_spec (s : Solid A h p x) (lt : i < x.length) :
    let out := suffix (A,p,i)
    Extends A out.1.1 ∧ Root out.1.1 out.1.2 (x.drop i) ∧ out.2 ≤ 6 + 125*h := by
  obtain ⟨ext,tree,dep,fee⟩ := tail_spec s lt
  simp only [suffix,Spine.apply_eq,s.height]
  exact ⟨ext,tree.root,by unfold tailRun at dep fee; omega⟩

end GMP.Panels.Rope

namespace GMP.Panels.Rope

open GMP.Cost GMP.Graphic

variable {A B C : Store} {p q r u v : Ref} {h i j k : ℕ}
  {x y z a b : List ℕ}


def strip (z : Focus) : Run Result :=
  branch (Cost.lt z.2.2 (len z.2.1)) (fun _ => suffix z) (fun _ => ret (z.1,nil))

theorem strip_checked : Checked Bit strip := by certify_cost [suffix_checked]

theorem strip_spec (s : Root A p x) (i : ℕ) :
    let out := strip (A,p,i)
    Extends A out.1.1 ∧ Root out.1.1 out.1.2 (x.drop i) ∧ out.2 ≤ 8 + 125*ht p := by
  simp only [strip,Cost.branch,Cost.lt,s.size,decide_eq_true_eq]
  split
  · next lt =>
    obtain ⟨ext,tree,fee⟩ := suffix_spec (s.shape.full (by rw [s.size]; omega)) lt
    exact ⟨ext,tree,by omega⟩
  next gt =>
    rw [List.drop_eq_nil_of_le (le_of_not_gt gt)]
    exact ⟨.refl _,.nil _,by simp [ret]; omega⟩

end GMP.Panels.Rope
