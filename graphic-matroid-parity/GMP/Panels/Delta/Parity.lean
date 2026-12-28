import GMP.Panels.Delta.Append

/-!
# Symmetric difference with reusable flags

Each input label array is duplicate-free. A pass marks one input,
appends the unmarked identifiers from the other, and clears precisely
the flags it set. A second pass interchanges the roles. The permanent
scratch array is initialized once and restored after every call.
-/

namespace GMP.Panels.Delta

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.FrozenChart GMP.Panels.Commit Finset
open scoped Classical symmDiff

variable {n m k i j c : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B C A : h.Bag} {ε : Bool} {J : h.Peak}
  {Z : Positions (Row n m)} {L U : Ledger} {r w : Row n m} {p : h.Loose}
  {g : h.Group} {xs : List (Row n m)} {u : Fin m}

attribute [local irreducible] charts pack


open Decoder

variable {Q R : UMP.Selection m} {x y : Labels} {d : Array Bool}

def active (d : Array Bool) (j : ℕ) : Bool := d[j]?.getD false

structure Marks (Q : UMP.Selection m) (d : Array Bool) : Prop where
  size : d.size = m
  mem : ∀ u : Fin m, active d u.val = true ↔ u ∈ Q

theorem clear_marks (m : ℕ) :
    Marks (∅ : UMP.Selection m) (Array.replicate m false) :=
  ⟨Array.size_replicate,fun u => by simp [active]⟩

theorem recorded_iff (ok : Recorded Q x) (u : Fin m) : u.val ∈ x.toList ↔ u ∈ Q := by
  rw [ok.2]
  simp [← Fin.ext_iff]

abbrev Flags := Labels × Array Bool

def tint (b : Bool) (z : ℕ × Flags) : Run Flags :=
  Cost.bind (Cost.read z.2.1 z.1 0) fun j =>
    Cost.edit z.2 j b

def paint (b : Bool) (z : Flags) : Run Flags :=
  Cost.bind (Cost.size z.1) fun n => bounded (tint b) (n,z)

theorem tint_checked (b : Bool) : Checked Bit (tint b) := by certify_cost
theorem paint_checked (b : Bool) : Checked Bit (paint b) := by
  certify_cost [bounded_checked (tint_checked b)]

theorem paint_eq (x : Labels) (d : Array Bool) (b : Bool) :
    let q := paint b (x,d)
    q.1.1 = x ∧ q.1.2.size = d.size ∧
      (∀ i < d.size, active q.1.2 i = if i ∈ x.toList then b else active d i) ∧
      q.2 ≤ 3+5*x.size := by
  let P := fun n (z : Flags) => z.1 = x ∧ z.2.size = d.size ∧
    ∀ i < d.size, active z.2 i = if i ∈ x.toList.take n then b else active d i
  have init : P 0 (x,d) := by simp [P]
  have step n (hn : n < x.size) z (hz : P n z) :
      P (n+1) (tint b (n,z)).1 ∧ (tint b (n,z)).2 ≤ 3 := by
    obtain ⟨left,sz,prev⟩ := hz
    simp only [P,tint,Cost.bind,Cost.read,left,Array.getElem?_eq_getElem hn,
      Option.getD_some,Cost.edit,Cost.write,Array.size_setIfInBounds,sz]
    refine ⟨⟨trivial,trivial,?_⟩,le_rfl⟩
    intro i hi
    rw [List.take_succ_eq_append_getElem (by simpa using hn)]
    have j : i < z.2.size := hi.trans_eq sz.symm
    by_cases eq : x[n] = i
    · simp [active,eq,j]
    simp [active,eq,Ne.symm eq] at prev ⊢
    exact prev i hi
  obtain ⟨ok,fee⟩ := Reduction.ArrayCode.loop_bound (body := fun n s => tint b (n,s)) P init step
  simp only [paint,Cost.bind,Cost.size,bounded]
  refine ⟨ok.1,ok.2.1,?_,by omega⟩
  have full : x.toList.take x.size = x.toList := List.take_of_length_le (by simp)
  simpa only [full] using ok.2.2

end GMP.Panels.Delta

namespace GMP.Panels.Delta

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.FrozenChart GMP.Panels.Commit Finset
open scoped Classical symmDiff

variable {n m k i j c : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B C A : h.Bag} {ε : Bool} {J : h.Peak}
  {Z : Positions (Row n m)} {L U : Ledger} {r w : Row n m} {p : h.Loose}
  {g : h.Group} {xs : List (Row n m)} {u : Fin m}

attribute [local irreducible] charts pack


open Decoder

variable {Q R : UMP.Selection m} {x y : Labels} {d : Array Bool}

theorem painted (ok : Marks (∅ : UMP.Selection m) d) (ry : Recorded R y) :
    let q := paint true (y,d)
    q.1.1 = y ∧ Marks R q.1.2 ∧ q.2 ≤ 3+5*y.size := by
  obtain ⟨eq,sz,bits,fee⟩ := paint_eq y d true
  refine ⟨eq,⟨sz.trans ok.size,fun u => ?_⟩,fee⟩
  rw [bits _ (u.isLt.trans_eq ok.size.symm)]
  simp only [recorded_iff ry]
  split <;> simp_all only [ok.mem,notMem_empty]

theorem wiped (ok : Marks R d) (ry : Recorded R y) :
    let q := paint false (y,d)
    q.1.1 = y ∧ Marks (∅ : UMP.Selection m) q.1.2 ∧ q.2 ≤ 3+5*y.size := by
  obtain ⟨eq,sz,bits,fee⟩ := paint_eq y d false
  refine ⟨eq,⟨sz.trans ok.size,fun u => ?_⟩,fee⟩
  rw [bits _ (u.isLt.trans_eq ok.size.symm)]
  simp only [recorded_iff ry]
  split <;> simp_all only [ok.mem,notMem_empty,Bool.false_eq_true]

abbrev Selection := Flags × Labels

def choose (z : ℕ × Selection) : Run Selection :=
  Cost.bind (Cost.read z.2.1.1 z.1 0) fun i =>
  branch (Cost.read z.2.1.2 i false)
    (fun _ => ret z.2)
    (fun _ => frame Cost.appendCell (z.2.1,z.2.2,i))

def remove (z : Flags) : Run Selection :=
  Cost.bind (Cost.size z.1) fun n =>
  Cost.bind (Cost.extend (n,z) 0 0) fun v =>
    bounded choose (v.1.1,v.1.2,v.2)

theorem choose_checked : Checked Bit choose := by
  certify_cost [Checked.frame (W := Flags) push_checked]

theorem remove_checked : Checked Bit remove := by
  have mv : Move Bit (fun v : (ℕ × Flags) × Labels => (v.1.1,v.1.2,v.2)) := by
    certify_cost
  exact Checked.bind (.size (.fst .arg)) (.input Move.swap
    (.pipe (.extend .index (.lit .index 0) (.lit .index 0))
      (.input mv (bounded_checked choose_checked))))

def remainder (d : Array Bool) (x : Labels) (n : ℕ) :=
  (x.toList.take n).filter (fun i => !active d i)

theorem remainder_step (d : Array Bool) (h : i < x.size) :
    remainder d x (i+1) =
      if active d x[i] then remainder d x i else remainder d x i ++ [x[i]] := by
  cases hit : active d x[i] <;> simp [remainder,List.take_succ_eq_append_getElem
    (show i < x.toList.length by simpa),hit]

end GMP.Panels.Delta

namespace GMP.Panels.Delta

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.FrozenChart GMP.Panels.Commit Finset
open scoped Classical symmDiff

variable {n m k i j c : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B C A : h.Bag} {ε : Bool} {J : h.Peak}
  {Z : Positions (Row n m)} {L U : Ledger} {r w : Row n m} {p : h.Loose}
  {g : h.Group} {xs : List (Row n m)} {u : Fin m}

attribute [local irreducible] charts pack


open Decoder

variable {Q R : UMP.Selection m} {x y : Labels} {d : Array Bool}

theorem remove_eq (x : Labels) (d : Array Bool) :
    let q := remove (x,d)
    q.1.1 = (x,d) ∧ q.1.2.toList = x.toList.filter (fun i => !active d i) ∧
      q.2 ≤ 5+10*x.size := by
  let P := fun i (z : Selection) =>
    z.1 = (x,d) ∧ z.2.toList = remainder d x i
  have init : P 0 ((x,d),#[]) := by simp [P,remainder]
  have step i (hi : i < x.size) z (hz : P i z) :
      P (i+1) (choose (i,z)).1 ∧ (choose (i,z)).2 ≤ 8 := by
    cases flag : active d x[i] <;>
      simp [P,choose,Cost.bind,hz.1,remainder_step d hi,Cost.read,hi,Cost.branch,
        Cost.ret,Cost.frame,Cost.appendCell,hz.2,show d[x[i]]?.getD false = _ from flag,flag]
  obtain ⟨ok,fee⟩ := Reduction.ArrayCode.loop_bound (body := fun i z => choose (i,z)) P init step
  have full : x.toList.take x.size = x.toList := List.take_of_length_le (by simp)
  simp only [remove,Cost.bind,Cost.size,Cost.extend,Cost.alloc,bounded,
    show (Array.replicate 0 0 : Labels) = #[] from rfl]
  refine ⟨ok.1,?_,by omega⟩
  simpa only [remainder,full] using ok.2

theorem remove_spec (marks : Marks R d) (rx : Recorded Q x) :
    let q := remove (x,d)
    q.1.1 = (x,d) ∧ Recorded (Q \ R) q.1.2 ∧ q.2 ≤ 5+10*x.size := by
  obtain ⟨eq,ls,price⟩ := remove_eq x d
  refine ⟨eq,?_,price⟩
  rw [Recorded,ls]
  refine ⟨rx.1.filter _,?_⟩
  intro j
  rw [List.mem_filter,rx.2,Bool.not_eq_true']
  constructor
  · rintro ⟨⟨u,hq,rfl⟩,bit⟩
    exact ⟨u,mem_sdiff.mpr ⟨hq,fun e => Bool.false_ne_true (bit.symm.trans ((marks.mem u).mpr e))⟩,rfl⟩
  rintro ⟨u,hu,rfl⟩
  obtain ⟨a,b⟩ := mem_sdiff.mp hu
  exact ⟨⟨u,a,rfl⟩,Bool.eq_false_iff.mpr (mt (marks.mem u).mp b)⟩

end GMP.Panels.Delta

namespace GMP.Panels.Delta

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.FrozenChart GMP.Panels.Commit Finset
open scoped Classical symmDiff

variable {n m k i j c : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B C A : h.Bag} {ε : Bool} {J : h.Peak}
  {Z : Positions (Row n m)} {L U : Ledger} {r w : Row n m} {p : h.Loose}
  {g : h.Group} {xs : List (Row n m)} {u : Fin m}

attribute [local irreducible] charts pack


open Decoder

variable {Q R : UMP.Selection m} {x y : Labels} {d : Array Bool}

abbrev Clash := Labels × Flags

def minus (z : Clash) : Run (Clash × Labels) :=
  Cost.bind (frame (paint true) z) fun q =>
  Cost.bind (frame remove (q.2.1,q.1,q.2.2)) fun v =>
  let t := frame (paint false) ((v.2.1.1,v.2.2),v.1,v.2.1.2)
  (((t.1.1.1,t.1.2),t.1.1.2),t.2)

theorem minus_checked : Checked Bit minus := by
  have first : Move Bit (fun q : Clash => (q.2.1,q.1,q.2.2)) := by certify_cost
  have second : Move Bit (fun v : Labels × Selection =>
      ((v.2.1.1,v.2.2),v.1,v.2.1.2)) := by certify_cost
  have third : Move Bit (fun t : (Labels × Labels) × Flags =>
      ((t.1.1,t.2),t.1.2)) := by certify_cost
  exact Checked.pipe (.frame (paint_checked true))
    (.pipe (.input first (.frame remove_checked))
      (.output (.input second (.frame (paint_checked false))) third))

theorem minus_spec (clean : Marks (∅ : UMP.Selection m) d)
    (rx : Recorded Q x) (ry : Recorded R y) :
    let q := minus (x,y,d)
    ∃ e z, Marks (∅ : UMP.Selection m) e ∧ Recorded (Q \ R) z ∧
      q.1 = ((x,y,e),z) ∧ q.2 ≤ 13+10*(x.size+y.size) := by
  obtain ⟨old,marks,fee⟩ := painted clean ry
  obtain ⟨eq,ok,price⟩ := remove_spec marks rx
  obtain ⟨new,empty,cost⟩ := wiped marks ry
  refine ⟨_,_,empty,ok,?_⟩
  simp only [minus,Cost.bind,Cost.frame,old,eq]
  exact ⟨Prod.ext (Prod.ext rfl (Prod.ext new rfl)) rfl,by omega⟩

end GMP.Panels.Delta

namespace GMP.Panels.Delta

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.FrozenChart GMP.Panels.Commit Finset
open scoped Classical symmDiff

variable {n m k i j c : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B C A : h.Bag} {ε : Bool} {J : h.Peak}
  {Z : Positions (Row n m)} {L U : Ledger} {r w : Row n m} {p : h.Loose}
  {g : h.Group} {xs : List (Row n m)} {u : Fin m}

attribute [local irreducible] charts pack


open Decoder

variable {Q R : UMP.Selection m} {x y : Labels} {d : Array Bool}

def cancel (z : Clash) : Run (Array Bool × Labels) :=
  Cost.bind (minus z) fun q =>
  Cost.bind (frame minus (q.2,q.1.2.1,q.1.1,q.1.2.2)) fun v =>
    frame join (v.2.1.2.2,v.2.2,v.1)

theorem cancel_checked : Checked Bit cancel := by
  have first : Move Bit (fun q : Clash × Labels => (q.2,q.1.2.1,q.1.1,q.1.2.2)) := by
    certify_cost
  have second : Move Bit (fun v : Labels × Clash × Labels =>
      (v.2.1.2.2,v.2.2,v.1)) := by certify_cost
  exact Checked.pipe minus_checked (.pipe (.input first (.frame minus_checked))
    (.input second (.frame join_checked)))

theorem smaller (Q R : UMP.Selection m) : (Q ∆ R).card ≤ Q.card + R.card := by
  rw [Finset.symmDiff_def]
  exact (card_union_le _ _).trans
    (Nat.add_le_add (card_le_card sdiff_subset) (card_le_card sdiff_subset))

theorem cancel_spec (clean : Marks (∅ : UMP.Selection m) d)
    (rx : Recorded Q x) (ry : Recorded R y) :
    let q := cancel (x,y,d)
    ∃ e z, Marks (∅ : UMP.Selection m) e ∧ Recorded (Q ∆ R) z ∧
      q.1 = (e,z) ∧ q.2 ≤ 31+28*(Q.card+R.card) := by
  obtain ⟨e,u,a,b,c,cost⟩ := minus_spec clean rx ry
  obtain ⟨e',v,g,h,i,bill⟩ := minus_spec a ry rx
  have disj : Disjoint (Q \ R) (R \ Q) :=
    Finset.disjoint_left.mpr (fun _ l r => (mem_sdiff.mp l).2 (mem_sdiff.mp r).1)
  obtain ⟨eq,fee⟩ := join_spec u v
  have sz : v.size ≤ R.card := (size_recorded h).trans_le (card_le_card sdiff_subset)
  rw [size_recorded rx,size_recorded ry] at cost bill
  rw [Finset.symmDiff_def]
  refine ⟨_,_,g,union_recorded b h disj,?_⟩
  simp only [cancel,Cost.bind,Cost.frame,c,i,eq]
  exact ⟨trivial,by omega⟩

end GMP.Panels.Delta
