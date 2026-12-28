import GMP.Near.Filter.Write

/-!
# Thresholds of a local numerical request

Empty owners have no current records. In that case the additional
channels are filled with zeros without calling the user procedure.
-/

namespace GMP.Near.Filter

open GMP.Cost GMP.Near.Fixed GMP.Near.Reps GMP.Queries.Digit GMP.Reduction.ArrayCode

abbrev Ticket (E : Type) := Index.Search.Ticket (Scene E)
abbrev Trial (E : Type) := Ticket E × ℕ

variable {E : Type}

def site (x : Ticket E) := x.1.1.1.1
def user (x : Ticket E) := x.1.1.2
def choice (x : Ticket E) := x.1.1.1.2.2.1
def cols (x : Ticket E) := x.1.1.1.2.2.2
def issue (rev : Bool) (x : Ticket E) : Query := (rev,cols x)
def excluded (x : Ticket E) := x.1.2

def offer (d : Cell.Chart) (m : Sparse) (c : Aggregate.Choice) (q : Query)
    (e : E) (x : ℕ) (p : Palette) : Ticket E := ((((d,m,c,q.2),e),x),p)

def edgeTest (rev : Bool) (v : Trial E) :=
  edgeBound (issue rev v.1) (excluded v.1) v.2

def edgeTestFormula (rev : Bool) : Formula Bit (edgeTest (E := E) rev) := by fixed_formula

def edgeCuts (E : Type) (rev : Bool) :=
  Index.Reader.readFixed edgeSize (edgeTestFormula (E := E) rev)

theorem edgeCuts_spec (E : Type) (rev : Bool) : ∃ B, ∀ v : Ticket E,
    (edgeCuts E rev).Returns v edgeSize (edgeBound (issue rev v) (excluded v)) B :=
  Index.Reader.fixed _ _

namespace Bounds

def fallback (rev : Bool) (x : Trial E) :=
  repBound (issue rev x.1) (excluded x.1) (fun _ => 0) x.2

def prepared (x : Trial E) :=
  (x.2-34,x.1.1.1.1.1.2.2,choice x.1,cols x.1)

def needed (x : Trial E) := decide (34 ≤ x.2) && decide (0 < Cell.length x.1.1.1.1.1)

def baseFormula (rev : Bool) : Formula Bit (fallback (E := E) rev) := by fixed_formula
def preFormula : Formula Bit (prepared (E := E)) := by fixed_formula
def neededFormula : Formula Bit (needed (E := E)) := by fixed_formula

def simple (rev : Bool) := Micro.Code.fixed (fun _ => 0) (baseFormula (E := E) rev)

variable (p : Pack E)

abbrev Saved := Details × ℕ × Palette × ℕ

def compute (x : Trial E) :=
  Cost.bind (preFormula.run x) fun v => p.cut (user x.1,v)

theorem checkedCompute : Checked Bit (fun x => keep x (compute p x)) := by
  have pre : Move Bit (fun v : Trial E × ℕ × ℕ × Aggregate.Choice × Short.Columns =>
      ((v.1.1.1.1.1,v.1.1.1.2,v.1.1.2,v.1.2),v.1.1.1.1.2,v.2)) := by certify_cost
  have post : Move Bit (fun v : Saved × Cut E × ℕ =>
      (((((v.1.1,v.2.1.1),v.1.2.1),v.1.2.2.1),v.1.2.2.2),v.2.2)) := by certify_cost
  exact letKeep (e := id) preFormula.check
    (.output (.input pre (.frame p.cut_checked)) post)

def ask (rev : Bool) (x : Trial E) :=
  branch (neededFormula.run x) (fun _ => compute p x) (fun _ => (simple rev).run x)

def reader (rev : Bool) : Index.Reader (Ticket E) where
  count := repSize p.k
  read := ask p rev
  check := branchKeep (e := id) (y := compute p) (z := (simple rev).run)
    neededFormula.check (checkedCompute p) (simple rev).checked

end Bounds
end GMP.Near.Filter

namespace GMP.Near.Filter.Bounds

open GMP.Cost GMP.Near.Reps

variable {E : Type} {p : Pack E} {d : Cell.Chart} {e : E} {f : Descriptor}
  {x i M C : ℕ} {q : Query} {c : Aggregate.Choice} {P : ℕ → Prop}
  {v : Ticket E} {rev : Bool}

structure Cap (E : Type) (rev : Bool) (M : ℕ) : Prop where
  test : ∀ x : Trial E, (neededFormula.run x).2 ≤ M
  base : ∀ x : Trial E, ((simple rev).run x).2 ≤ M
  prepare : ∀ x : Trial E, (preFormula.run x).2 ≤ M

theorem cap (E : Type) (rev : Bool) : ∃ M, Cap E rev M := by
  obtain ⟨A,l⟩ := (neededFormula (E := E)).bounded
  obtain ⟨B,d,b⟩ := (simple (E := E) rev).time
  obtain ⟨K,r⟩ := (preFormula (E := E)).bounded
  refine ⟨A+B+K,fun _ => (l _).trans (by omega),?_,fun _ => (r _).trans (by omega)⟩
  intro x
  have low : ((simple rev).run x).2 ≤ B := by simpa using b x
  omega

def fee (C M : ℕ) := C+2*M+2

def bounds (p : Pack E) (rev : Bool) (v : Ticket E) :=
  if 0 < Cell.length (site v) then cutValue p (site v) (user v) (issue rev v) (choice v)
  else fun _ => 0

theorem lookup (h : Cap E rev M)
    (a : Demand p (site v) (user v) f (issue rev v) (choice v) P C)
    (hi : i < repSize p.k) :
    let y := ask p rev (v,i)
    y.1 = repBound (issue rev v) (excluded v) (bounds p rev v) i ∧ y.2 ≤ fee C M := by
  have watch := h.test (v,i)
  have test : needed (v,i) = true ↔ 34 ≤ i ∧ 0 < Cell.length (site v) := by
    simp [needed,site]
  simp only [ask,branch,neededFormula.value,test]
  by_cases ok : 34 ≤ i ∧ 0 < Cell.length (site v)
  · rw [ite_eq_left ok]
    have paid := a.cuts ok.2 (i-34) (by unfold repSize at hi; omega)
    have pr := h.prepare (v,i)
    simp only [compute,Cost.bind,preFormula.value,prepared,fee]
    refine ⟨?_,?_⟩
    · rw [repBound,ite_eq_right (by omega : ¬i < 2),ite_eq_right (by omega : ¬i < 34),
        bounds,ite_eq_left ok.2]
      rfl
    change _+(_+(p.cut (user v,i-34,(site v).2.2,choice v,cols v)).2+1)+1 ≤ _
    change (p.cut (user v,i-34,(site v).2.2,choice v,cols v)).2 ≤ C at paid
    omega
  rw [ite_eq_right ok]
  have paid := h.base (v,i)
  refine ⟨?_,by unfold fee; omega⟩
  rw [(simple rev).value]
  simp only [fallback,repBound,bounds]
  split_ifs <;> first | rfl | omega

theorem returns (h : Cap E rev M)
    (a : Demand p (site v) (user v) f (issue rev v) (choice v) P C) :
    (reader p rev).Returns v (repSize p.k)
      (repBound (issue rev v) (excluded v) (bounds p rev v)) (fee C M) :=
  ⟨rfl,fun _ hi => lookup h a hi⟩

end GMP.Near.Filter.Bounds
