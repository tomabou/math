import GMP.Near.Geo.Empty
import GMP.Greedy.Find

/-!
# A charged scan that stops at the first retained entry

The body may drop an obsolete record, in which case one unit
of potential pays for this iteration. The last iteration returns
an answer without spending potential.
-/

namespace GMP.Near.Geo

open GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Queries.Digit GMP.Reduction.ArrayCode

variable {X S : Type}

def Paid (I : S → ℕ → Prop) (P : ℕ → Prop) (k r a : ℕ) (z : Run (S × ℕ)) :=
  ∃ t ≤ r, I z.1.1 t ∧ P z.1.2 ∧ z.2 + k*t ≤ k*r + a

variable {I : S → ℕ → Prop} {P : ℕ → Prop} {k r a b t : ℕ} {z : Run (S × ℕ)}

theorem Paid.more (h : Paid I P k r a z) (le : a ≤ b) : Paid I P k r b z := by
  obtain ⟨u,lt,g,ok,c⟩ := h
  exact ⟨u,lt,g,ok,c.trans (Nat.add_le_add_left le _)⟩

theorem Paid.raise (h : Paid I P k r a z) (le : k ≤ t) : Paid I P t r a z := by
  obtain ⟨u,lt,g,ok,c⟩ := h
  refine ⟨u,lt,g,ok,?_⟩
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le le
  have low := Nat.mul_le_mul_left w lt
  rw [Nat.add_mul,Nat.add_mul]
  omega

abbrev Result (S : Type) := (S × ℕ) × Bool

def Action (I : S → ℕ → Prop) (P : ℕ → Prop) (k : ℕ) (f : S → Run (Result S)) :=
  ∀ p n, I p n → let y := f p
  y.2+3 ≤ k ∧
    (y.1.2 = true ∧ y.1.1.1 = p ∧ P y.1.1.2 ∨
      y.1.2 = false ∧ ∃ t < n, I y.1.1.1 t)

def loopBody (f : S → Run (Result S)) (_ : ℕ) (s : S × ℕ) := f s.1

theorem until_paid {f : S → Run (Result S)} (act : Action I P k f)
    {p : S} (ok : I p r) (fuel : r < t) (i j : ℕ) :
    Paid I P k r k (untilFrom (loopBody f) t i (p,j)) := by
  induction t generalizing p r i j with
  | zero => exact (Nat.not_lt_zero _ fuel).elim
  | succ t ih =>
    obtain ⟨cost,done|next⟩ := act p r ok
    · obtain ⟨flag,same,hit⟩ := done
      simp only [Paid,untilFrom,loopBody,flag,ite_true,same]
      exact ⟨r,le_rfl,ok,hit,by omega⟩
    obtain ⟨flag,l,decr,g⟩ := next
    obtain ⟨u,lt,valid,hit,spent⟩ := ih g (by omega) (i+1) (f p).1.1.2
    simp only [Prod.mk.eta] at spent
    simp only [untilFrom,loopBody,flag,Bool.false_eq_true,ite_false]
    refine ⟨u,lt.trans decr.le,valid,hit,?_⟩
    have step := Nat.mul_le_mul_left k (show l+1 ≤ r from decr)
    rw [Nat.mul_succ] at step
    omega

def scan (f : X × S → Run (Result S)) {n : X → ℕ} (size : Formula Bit n) (z : X × S) :=
  Cost.bind (size.run z.1) fun t => repeatUntil t (loopBody (fun s => f (z.1,s))) (z.2,0)

theorem checkedScan {f : X × S → Run (Result S)} {n : X → ℕ}
    (h : Checked Bit (fun z => keep z.1 (f z))) (size : Formula Bit n) :
    Checked Bit (fun z => keep z.1 (scan f size z)) := by
  have pre : Move Bit (fun z : ℕ × (X × ℕ) × S × ℕ =>
      (z.2.1.2,z.2.1.1,z.2.2.1)) := by certify_cost
  have post : Move Bit (fun z : ℕ × X × Result S =>
      (((z.2.1,z.1),z.2.2.1),z.2.2.2)) := by certify_cost
  have it := Checked.output (.input pre (.frame h)) post
  have run := Greedy.checkedUntil (bound := fun z : X × ℕ => z.2)
    (body := fun i z => loopBody (fun s => f (z.1,s)) i) (.snd .arg) it
  have enter : Move Bit (fun z : (X × S) × ℕ => ((z.1.1,z.2),z.1.2,(0 : ℕ))) := by
    certify_cost
  exact letKeep (e := Prod.fst) (Formula.focus (.fst .arg) size).check
    (.input enter (.output run (.split .fst .arg)))

theorem scan_paid {f : X × S → Run (Result S)} {n : X → ℕ}
    {x : X} {p : S} (size : Formula Bit n) (act : Action I P k (fun s => f (x,s)))
    (ok : I p r) (fuel : r < n x) :
    Paid I P k r (k+(size.run x).2+1) (scan f size (x,p)) := by
  obtain ⟨u,lt,valid,hit,spent⟩ := until_paid act ok fuel 0 0
  simp only [scan,Cost.bind,size.value,repeatUntil,Paid]
  exact ⟨u,lt,valid,hit,by omega⟩

end GMP.Near.Geo

/-!
# Inspecting the first element of one product list

The observer receives one actual tag. Its first result indicates
that the record is still usable. The second is a witness, or
zero if the comparison test fails.
-/

namespace GMP.Near.Geo

open GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Queries.Digit GMP.Reduction.ArrayCode

abbrev Verdict := Bool × ℕ

structure Observer (E : Type) where
  call : E × Tag → Run Verdict
  check : Checked Bit (fun x => keep x (call x))

namespace Probe

variable {E : Type}

abbrev Env (E : Type) := E × Data × ℕ
abbrev Row (E : Type) := Env E × Sparse
abbrev Head (E : Type) := Row E × ℕ
abbrev Report (E : Type) := Head E × Verdict

def front (x : Row E) :=
  let a := x.1.2.1.1.cell x.1.2.2 0
  read (x.2,a)

def payload (x : Head E) := tag x.1.1.2.1 (x.2-1)

def links (x : Report E) :=
  let base := x.1.1.1.2.2*(x.1.1.1.2.1.1.space+1)
  let j := base+x.1.2
  let old := read (x.1.1.2,j)
  (base,old)

def headFormula : Formula Bit (front (E := E)) := by fixed_formula [readFormula]
def itemFormula : Formula Bit (payload (E := E)) := by fixed_formula
def linksFormula : Formula Bit (links (E := E)) := by fixed_formula [readFormula]

def discard (v : Report E) : Run (Result Sparse) :=
  Cost.bind (linksFormula.run v) fun r =>
  let p := Sparse.setAt (v.1.1.2,r)
  (((p.1,0),false),p.2)

theorem checkedDiscard : Checked Bit (fun v : Report E => keep v.1.1.1 (discard v)) := by
  have pre : Move Bit (fun x : Report E × ℕ × ℕ =>
      (x.1.1.1.1,x.1.1.1.2,x.2)) := by certify_cost
  have post : Move Bit (fun x : Env E × Sparse => (x.1,(x.2,(0 : ℕ)),false)) := by
    certify_cost
  exact letKeep linksFormula.check (.output (.input pre (.frame Sparse.setAt_checked)) post)

def report (x : Report E) : Run (Result Sparse) :=
  branch (ret x.2.1) (fun _ => ret ((x.1.1.2,x.2.2),true)) (fun _ => discard x)

theorem checkedReport : Checked Bit (fun v : Report E => keep v.1.1.1 (report v)) := by
  have yes : Move Bit (fun v : Report E => (v.1.1.1,(v.1.1.2,v.2.2),true)) := by
    certify_cost
  exact branchKeep (e := fun v : Report E => v.1.1.1)
    (y := fun v => ret ((v.1.1.2,v.2.2),true)) (z := discard)
    (.value .bit (.fst (.snd .arg))) (.value yes) checkedDiscard

variable (g : Observer E)

def inspect (g : Observer E) (x : Head E) :=
  Cost.bind (itemFormula.run x) fun t => g.call (x.1.1.1,t)

theorem checkedInspect : Checked Bit (fun x => keep x (inspect g x)) := by
  have pre : Move Bit (fun v : Head E × Tag =>
      ((v.1.1.1.2,v.1.1.2,v.1.2),v.1.1.1.1,v.2)) := by certify_cost
  have post : Move Bit (fun v : ((Data × ℕ) × Sparse × ℕ) × (E × Tag) × Verdict =>
      ((((v.2.1.1,v.1.1),v.1.2.1),v.1.2.2),v.2.2)) := by certify_cost
  exact letKeep itemFormula.check (.output (.input pre (.frame g.check)) post)

def inspectIf (g : Observer E) (x : Head E) :=
  branch (Cost.eq x.2 0) (fun _ => ret ((x.1.2,0),true))
    (fun _ => Cost.bind (inspect g x) fun y => report (x,y))

theorem checkedIf : Checked Bit (fun x => keep x.1.1 (inspectIf g x)) := by
  have yes : Move Bit (fun v : Head E => (v.1.1,(v.1.2,(0 : ℕ)),true)) := by certify_cost
  exact branchKeep (e := fun v : Head E => v.1.1)
    (y := fun v => ret ((v.1.2,0),true))
    (z := fun v => Cost.bind (inspect g v) fun y => report (v,y))
    (.idx .eq (.snd .arg) (.lit .index 0))
    (.value yes) (.pipe (checkedInspect g) checkedReport)

def run (g : Observer E) (v : Row E) :=
  Cost.bind (headFormula.run v) fun j => inspectIf g (v,j)

theorem checked : Checked Bit (fun x => keep x.1 (run g x)) :=
  letKeep (e := Prod.fst) headFormula.check (checkedIf g)

def fuel (x : Env E) := workLimit x.2.1.1 (size x.2.1)+1
def fuelFormula : Formula Bit (fuel (E := E)) := by fixed_formula

def seek (g : Observer E) := scan (run g) fuelFormula

theorem checkedSeek : Checked Bit (fun x => keep x.1 (seek g x)) :=
  checkedScan (checked g) fuelFormula

end Probe
end GMP.Near.Geo

namespace GMP.Near.Geo.Probe

open GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Queries.Digit GMP.Reduction.ArrayCode

structure Bounds (E : Type) (b : ℕ) : Prop where
  head : ∀ x : Row E, (headFormula.run x).2 ≤ b
  item : ∀ x : Head E, (itemFormula.run x).2 ≤ b
  link : ∀ x : Report E, (linksFormula.run x).2 ≤ b
  size : ∀ x : Env E, (fuelFormula.run x).2 ≤ b

theorem bounded (E : Type) : ∃ b, Bounds E b := by
  obtain ⟨a,h⟩ := (headFormula (E := E)).bounded
  obtain ⟨c,p⟩ := (itemFormula (E := E)).bounded
  obtain ⟨d,q⟩ := (linksFormula (E := E)).bounded
  obtain ⟨t,u⟩ := (fuelFormula (E := E)).bounded
  exact ⟨a+c+d+t,fun x => (h x).trans (by omega),fun x => (p x).trans (by omega),
    fun x => (q x).trans (by omega),fun x => (u x).trans (by omega)⟩

variable {E : Type} {b : ℕ} {x : Row E} {j : ℕ} {y : Verdict}

def result (x : Row E) (j : ℕ) (y : Verdict) : Result Sparse :=
  if y.1 then ((x.2,y.2),true)
  else ((Book.remove x.1.2.1.1 x.1.2.2 j x.2,0),false)

theorem discard_eq (h : Bounds E b) :
    let z := discard ((x,j+1),y)
    z.1 = ((Book.remove x.1.2.1.1 x.1.2.2 j x.2,0),false) ∧ z.2 ≤ b+37 := by
  have c := h.link ((x,j+1),y)
  simp only [discard,Cost.bind,linksFormula.value]
  refine ⟨?_,?_⟩
  · simp only [Book.remove,links,Dim.cell,Nat.add_zero,put]
  exact (Nat.add_le_add_right (Nat.add_le_add c (Sparse.bound_setAt _ _ _)) 1)

theorem report_eq (h : Bounds E b) :
    let z := report ((x,j+1),y)
    z.1 = result x j y ∧ z.2 ≤ b+38 := by
  cases eq : y.1
  · obtain ⟨r,c⟩ := discard_eq (x := x) (y := y) (j := j) h
    simp only [report,result,branch,ret,eq,Bool.false_eq_true,ite_false,r]
    exact ⟨trivial,by omega⟩
  simp only [report,result,branch,ret,eq,ite_true]
  exact ⟨trivial,by omega⟩

def compare (g : Observer E) (x : Row E) (j : ℕ) :=
  g.call (x.1.1,tag x.1.2.1 j)

theorem inspect_eq (g : Observer E) (x : Row E) (j : ℕ) :
    inspect g (x,j+1) = ((compare g x j).1,
      (itemFormula.run (x,j+1)).2 + (compare g x j).2+1) := by
  simp only [inspect,Cost.bind,itemFormula.value,payload,Nat.add_sub_cancel,compare]

theorem nonempty (h : Bounds E b) (g : Observer E) (f : front x = j+1) :
    let z := run g x
    z.1 = result x j (compare g x j).1 ∧ z.2+3 ≤ (compare g x j).2+3*b+46 := by
  obtain ⟨r,c⟩ := report_eq (x := x) (j := j) (y := (compare g x j).1) h
  have a := h.head x
  have l := h.item (x,j+1)
  simp only [run,Cost.bind,headFormula.value,f,inspectIf,branch,Cost.eq,decide_eq_true_eq,
    Nat.succ_ne_zero,ite_false,inspect_eq,r]
  exact ⟨trivial,by omega⟩

theorem empty (h : Bounds E b) (g : Observer E) (f : front x = 0) :
    let z := run g x
    z.1 = ((x.2,0),true) ∧ z.2+3 ≤ b+6 := by
  have a := h.head x
  simp only [run,Cost.bind,headFormula.value,f,inspectIf,branch,Cost.eq,decide_eq_true_eq,ite_true,ret]
  exact ⟨trivial,by omega⟩

end GMP.Near.Geo.Probe

/-!
# Correctness contract for a scalar observer

The liveness flag is evaluated before asking whether a point
passes. Only the decision to pass must be constant across live
points in one comparison class. Their returned witnesses may differ.
-/

namespace GMP.Near.Geo

open GMP.Cost

structure Test (d : Data) (V : Live) (q : Array ℕ) where
  accepts : ℕ → Prop
  result : ℕ → Prop
  same : ∀ j < size d, ∀ l < size d, V (tag d j) → V (tag d l) → Same d q j l →
    (accepts j ↔ accepts l)

variable {d : Data} {V : Live} {q : Array ℕ} {E : Type} {u : Block} {t j l r : ℕ}

def Evaluates (T : Test d V q) (g : Observer E) (e : E) (c : ℕ) :=
  ∀ j < size d, let y := g.call (e,tag d j)
    y.2 ≤ c ∧ (y.1.1 = true ↔ V (tag d j)) ∧
      (V (tag d j) → (y.1.2 ≠ 0 ↔ T.accepts j) ∧ (y.1.2 ≠ 0 → T.result y.1.2))

def Answer (T : Test d V q) (A : ℕ → Prop) (r : ℕ) :=
  (r ≠ 0 → T.result r) ∧
    (r = 0 → ∀ j < size d, A j → V (tag d j) → ¬T.accepts j)

def foundRow (d : Data) (q : Array ℕ) (u : Block) (t : ℕ) :=
  d.1.row u t (wanted d u t q)

def InRow (d : Data) (q : Array ℕ) (u : Block) (t : ℕ) (j : ℕ) :=
  u.member j ∧ location d u t j = wanted d u t q

structure RowOK (d : Data) (u : Block) (t : ℕ) : Prop where
  good : Good d
  done : Block.complete d.1.h (size d) u
  test : t < d.1.lists

theorem RowOK.lt (a : RowOK d u t) : foundRow d q u t < d.1.rows :=
  Dim.row_lt a.good.room a.done a.test (wanted_lt a.good a.done)

variable {p : Sparse} {L : Book} {T : Test d V q}

theorem RowOK.located (a : RowOK d u t) (b : Archive d all V p L)
    (hit : j ∈ L (foundRow d q u t)) : InRow d q u t j := by
  obtain ⟨v,s,x,_,eq⟩ := b.fromRow _ a.lt j hit
  obtain ⟨rfl,rfl,eq⟩ := Dim.row_eq a.good.room x.done a.done x.test
    (location_lt a.good x.done x.inside) a.test (wanted_lt (q := q) a.good a.done) eq
  exact ⟨x.inside,eq⟩

theorem RowOK.empty (a : RowOK d u t) (b : Archive d all V p L)
    (miss : L (foundRow d q u t) = []) :
    Answer T (InRow d q u t) 0 := by
  refine ⟨fun h => (h rfl).elim,?_⟩
  intro _ i _ x live _
  have hit := b.holds _ _ _ ⟨a.done,x.1,a.test⟩ trivial live
  rw [rowOf,x.2,← foundRow,miss] at hit
  exact List.not_mem_nil hit

theorem RowOK.retained (a : RowOK d u t) (x : InRow d q u t j)
    (usable : V (tag d j)) (yes : r ≠ 0 ↔ T.accepts j) (ok : r ≠ 0 → T.result r) :
    Answer T (InRow d q u t) r := by
  refine ⟨ok,?_⟩
  intro zero i hi y live wanted
  have eq := location_same a.done x.1 y.1 x.2 y.2
  exact yes.mpr ((T.same j (Block.covered a.done x.1) i hi usable live eq).mpr wanted) zero

end GMP.Near.Geo

namespace GMP.Near.Geo.Probe

open GMP.Cost

def rate (b c : ℕ) := c+3*b+46

variable {E : Type} {b c : ℕ} {V : Live} {z : Sorted} {q : Array ℕ}
  {T : Test z.1 V q} {u : Block} {t : ℕ} {g : Observer E} {e : E}

def guard (z : Sorted) (V : Live) (p : Sparse) (r : ℕ) := Valid (z,p) V r

def command (e : E) (z : Sorted) (q : Array ℕ) (u : Block) (t : ℕ) : Env E :=
  (e,z.1,foundRow z.1 q u t)

theorem action (h : Bounds E b) (law : Evaluates T g e c) (a : RowOK z.1 u t) :
    Action (guard z V) (Answer T (InRow z.1 q u t)) (rate b c)
      (fun p => run g (command e z q u t,p)) := by
  intro p n v
  obtain ⟨L,m,count⟩ := v.archive
  let w := foundRow z.1 q u t
  let x : Row E := (command e z q u t,p)
  have small : w < z.1.1.rows := a.lt
  have first : front x = Book.top (L w) := m.head _ small
  cases hit : L w with
  | nil =>
    obtain ⟨done,paid⟩ := empty h g (first.trans (by rw [hit]; rfl))
    refine ⟨paid.trans (by unfold rate; omega),Or.inl ?_⟩
    rw [done]
    exact ⟨rfl,rfl,a.empty m hit⟩
  | cons j tail =>
    obtain ⟨done,paid⟩ := nonempty (j := j) h g (first.trans (by rw [hit]; rfl))
    have atRow : InRow z.1 q u t j := a.located m (by change j ∈ L w; rw [hit]; exact List.mem_cons_self)
    obtain ⟨cost,live,answer⟩ := law j (Block.covered a.done atRow.1)
    change (compare g x j).2 ≤ c at cost
    change (compare g x j).1.1 = true ↔ _ at live
    refine ⟨paid.trans (Nat.add_le_add_right (Nat.add_le_add_right cost _) _),?_⟩
    rw [done]
    by_cases yes : (compare g x j).1.1 = true
    · obtain ⟨good,ok⟩ := answer (live.mp yes)
      rw [result,ite_eq_left yes]
      exact Or.inl ⟨rfl,rfl,a.retained atRow (live.mp yes) good ok⟩
    rw [result,ite_eq_right yes]
    have stale := mt live.mpr yes
    have dec := Book.pop_cost small hit
    change Book.volume z.1.1 L = n at count
    rw [count] at dec
    refine Or.inr ⟨rfl,Book.volume z.1.1 (Book.omitHead L w),by omega,?_⟩
    exact ⟨v.indexed,⟨_,m.pop small hit stale,rfl⟩,
      (show Book.volume z.1.1 (Book.omitHead L w) ≤ n by omega).trans v.credit⟩

theorem seek_paid (h : Bounds E b) (law : Evaluates T g e c) (a : RowOK z.1 u t)
    {p : Sparse} {r : ℕ} (v : Valid (z,p) V r) :
    Paid (guard z V) (Answer T (InRow z.1 q u t)) (rate b c) r (rate b c+b+1)
      (seek g (command e z q u t,p)) :=
  (scan_paid fuelFormula (action h law a) v (Nat.lt_succ_of_le v.bound)).more
    (Nat.add_le_add_right (Nat.add_le_add_left (h.size _) _) _)

end GMP.Near.Geo.Probe
