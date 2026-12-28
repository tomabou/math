import GMP.Near.Filter.Thresholds

/-!
# Visibility of every scalar product identifier

A valid identifier decodes to four full intervals. For uniform
observer semantics we also handle out-of-range identifiers. Any
decoded axis has its level and serial number in range, though
its serial number may be too large for that particular level.
Such a block contains no marked point and is never written.
-/

namespace GMP.Near.Filter

open GMP.Near.Cell GMP.Cost GMP.Near.Micro

def AllCold (d : Cell.Chart) (c : Bins.Cuts) (p : Sparse) :=
  ∀ i, cool d.1 p (productAt d.1 i) = true ↔ Reps.Free d c i

namespace Mask

def Clean (v : Shape) (p : Sparse) :=
  ∀ u : Geo.Block, u.2 < v.2 → warm v p u = true → Full v u

variable {d : Cell.Chart} {c : Bins.Cuts} {p : Sparse} {i j : ℕ}
  {u : Geo.Block}

theorem empty (v : Shape) : Clean v (Geo.blank (axisSize v)) := by
  intro u _ h
  simp [warm] at h

theorem next (a : Cell.Proper d) (h : Clean d.1 p) (hi : i < marks d c) :
    Clean d.1 (Mark.applyMark (((d,c),i),p)) := by
  intro u low hit
  have g := (annotated a hi).1
  have recover : Cell.decode d.1 (address d.1 u) = u :=
    Prod.ext (Guide.code_div _ low) (Guide.code_mod _ low)
  rcases eq_or_ne (address d.1 (marked d c i)) (address d.1 u) with eq|ne
  · have e := g.recover.symm.trans ((congrArg (Cell.decode d.1) eq).trans recover)
    exact e ▸ g
  apply h u low
  simp only [Mark.applyMark,Mark.location,Mark.target_eq hi,warm,Geo.outside ne] at hit
  exact hit

theorem clean (a : Cell.Proper d) (c : Bins.Cuts) : Clean d.1 (Mark.run (d,c)).1 := by
  have endState := sweep_spec (n := marks d c) (g := fun i p => Mark.applyMark (((d,c),i),p))
    (fun _ => Clean d.1) (empty d.1) (fun _ lt _ h => next a h lt)
  rw [Mark.run,Cost.bind_val,Mark.init.value,Geo.Edit.acted_eq Mark.amountCode Mark.work ((d,c),Geo.blank (Mark.capacity (d,c)))]
  exact endState

theorem low (a : Cell.Proper d) (i : ℕ) (hj : j < 4) :
    let b := Bins.axis (productAt d.1 i) j
    b.1 ≤ d.1.1 ∧ b.2 < d.1.2 := by
  have size : 0 < axisSize d.1 := Nat.mul_pos (Nat.succ_pos _) a.exact.pos
  have bound := parts_small size i j hj
  simp only [productAt,at_each,Cell.decode]
  exact ⟨Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul a.exact.pos).mpr bound),
    Nat.mod_lt _ a.exact.pos⟩

theorem axis (a : Cell.Proper d) (h : Clean d.1 p) (m : Masked d c p)
    (height : u.1 ≤ d.1.1) (bound : u.2 < d.1.2) :
    warm d.1 p u = true ↔ Hot d c u := by
  constructor
  · exact fun z => (m _ (h _ bound z)).mp z
  intro hot
  obtain ⟨_,i,_,inside⟩ := show Hot d c u from hot
  have full := a.exact.above (a.where_lt (Bins.cut c d.2.2 i)) height
  rw [show above (whereAt (d,Bins.cut c d.2.2 i)) u.1 = u from above_eq inside] at full
  exact (m _ full).mpr hot

theorem all (a : Cell.Proper d) (c : Bins.Cuts) : AllCold d c (Mark.run (d,c)).1 := by
  intro i
  have h (j) (hj : j < 4) :=
    axis a (clean a c) (Mark.spec a c) (low a i hj).1 (low a i hj).2
  simp only [cool,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true]
  have x := h 0 (by decide)
  have y := h 1 (by decide)
  have z := h 2 (by decide)
  have w := h 3 (by decide)
  dsimp [Bins.axis] at x y z w
  rw [x,y,z,w]
  constructor
  · rintro ⟨⟨⟨p,q⟩,r⟩,s⟩ j hj
    interval_cases j
    · exact p
    · exact q
    · exact r
    exact s
  exact fun l => ⟨⟨⟨l 0 (by decide),l 1 (by decide)⟩,l 2 (by decide)⟩,l 3 (by decide)⟩

end Mask
end GMP.Near.Filter

/-!
# Reading a tag during geometric search
-/

namespace GMP.Near.Filter.Inspect

open GMP.Cost GMP.Near.Fixed GMP.Near.Reps GMP.Queries.Digit GMP.Reduction.ArrayCode

abbrev Input (E : Type) := Ticket E × Geo.Tag
abbrev Args := Bins.Row × Aggregate.Choice × Short.Columns

variable {E : Type}

def fresh (x : Input E) :=
  let i := 2*x.2.2.2.1+1
  let j := 2*x.2.2.2.2+1
  decide (Geo.read (x.1.2.2,i) ≤ x.2.2.1) && decide (Geo.read (x.1.2.2,j) ≤ x.2.2.1)

def cold (x : Input E) :=
  let v := x.1.1.1.1.1.1
  let b := Cell.productAt v x.2.1
  Cell.coldTest (v,x.1.1.1.1.2.1,b)

def allowed (x : Input E) :=
  !(decide (pigment (x.1.2,x.2.2.2.1) = excluded x.1)) &&
  !(decide (pigment (x.1.2,x.2.2.2.2) = excluded x.1))

def differs (rev : Bool) (x : Input E) :=
  let l := Cell.raw x.1.1.1.1.1 x.2.2.2.1
  let r := Cell.raw x.1.1.1.1.1 x.2.2.2.2
  let q := issue rev x.1
  let a := raw (l,q)
  let b := raw (r,q)
  !(decide (a.toNat = b.toNat))

def argument (x : Input E) : Args :=
  (row x.1.1.1.1.1 x.2.2.2.1,choice x.1,cols x.1)

def valid (x : Input E) :=
  decide (x.2.2.2.1 < Cell.length x.1.1.1.1.1)

def freshFormula : Formula Bit (fresh (E := E)) := by fixed_formula [Geo.readFormula]
def coldFormula : Formula Bit (cold (E := E)) := by fixed_formula [Cell.coldFormula]
def allowedFormula : Formula Bit (allowed (E := E)) := by fixed_formula [pigmentFormula]
def differsFormula (rev : Bool) : Formula Bit (differs (E := E) rev) := by
  fixed_formula [rawFormula]
def validFormula : Formula Bit (valid (E := E)) := by fixed_formula
def argumentFormula : Formula Bit (argument (E := E)) := by fixed_formula

def trial (rev b : Bool) (x : Input E) :=
  let state := fresh x && (b || cold x)
  let query := allowed x && (b || differs rev x)
  (state,query)

def trialFormula (rev b : Bool) : Formula Bit (trial (E := E) rev b) := by
  fixed_formula [freshFormula,coldFormula,allowedFormula,differsFormula rev]

def choiceOf (b : Bool) (t : Geo.Tag) (allowed yes : Bool) :=
  if allowed then if yes then t.2.2.1+1 else if b then 0 else t.2.2.2+1 else 0

def report (b : Bool) (v : (Input E × Bool × Bool) × Bool) : Geo.Verdict :=
  (v.1.2.1,choiceOf b v.1.1.2 v.1.2.2 v.2)

def reportFormula (b : Bool) : Formula Bit (report (E := E) b) := by fixed_formula

end GMP.Near.Filter.Inspect

namespace GMP.Near.Filter.Inspect

open GMP.Cost GMP.Near.Fixed GMP.Near.Reps GMP.Queries.Digit GMP.Reduction.ArrayCode

abbrev Saved := Details × ℕ × Palette × Geo.Tag
abbrev Reply (E : Type) := Input E × Bool

variable {E : Type} (p : Pack E) (rev b : Bool)

def compute (v : Input E) :=
  Cost.bind (argumentFormula.run v) fun a => p.test (user v.1,a)

theorem checkedCompute : Checked Bit (fun v => keep v (compute p v)) := by
  have pre : Move Bit (fun z : Input E × Args =>
      ((z.1.1.1.1.1,z.1.1.1.2,z.1.1.2,z.1.2),z.1.1.1.1.2,z.2)) := by certify_cost
  have post : Move Bit (fun z : Saved × Probe E × Bool =>
      (((((z.1.1,z.2.1.1),z.1.2.1),z.1.2.2.1),z.1.2.2.2),z.2.2)) := by certify_cost
  exact letKeep (e := id) argumentFormula.check
    (.output (.input pre (.frame p.test_checked)) post)

def test (v : Input E) :=
  branch (validFormula.run v) (fun _ => compute p v) (fun _ => ret false)

theorem checkedTest : Checked Bit (fun v => keep v (test p v)) :=
  branchKeep (e := id) (y := compute p) (z := fun _ => ret false)
    validFormula.check (checkedCompute p) (.value (.save .bit (.lit .bit false)))

def decision (v : Reply E) :=
  Cost.bind ((trialFormula rev b).run v.1) fun z =>
  Cost.bind ((reportFormula b).run ((v.1,z),v.2)) ret

theorem checkedDecision : Checked Bit (fun v : Reply E => keep v.1 (decision rev b v)) := by
  let z := (trialFormula (E := E) rev b)
  have post : Move Bit (fun v : (Reply E × Bool × Bool) × Geo.Verdict =>
      (v.1.1.1,v.2)) := by certify_cost
  exact .bind (.input (.fst .arg) z.check)
    (.bind (.input (p := fun v : Reply E × Bool × Bool => ((v.1.1,v.2),v.1.2))
      (by certify_cost) (reportFormula b).check) (.value post))

def run (v : Input E) :=
  Cost.bind (test p v) fun y => decision rev b (v,y)

def observer : Geo.Observer (Ticket E) where
  call := run p rev b
  check := joinKeep (q := fun v y => decision rev b (v,y)) (checkedTest p) (checkedDecision rev b)

end GMP.Near.Filter.Inspect

namespace GMP.Near.Filter.Inspect

open GMP.Cost GMP.Near.Reps

variable {E : Type} {p : Pack E} {v : Ticket E} {b rev : Bool} {C M : ℕ}
  {P : ℕ → Prop} {f : Descriptor}

structure Bounded (E : Type) (rev b : Bool) (M : ℕ) : Prop where
  prep : ∀ x : Input E, (argumentFormula.run x).2 ≤ M
  range : ∀ x : Input E, (validFormula.run x).2 ≤ M
  flags : ∀ x : Input E, ((trialFormula rev b).run x).2 ≤ M
  result : ∀ z : (Input E × Bool × Bool) × Bool, ((reportFormula b).run z).2 ≤ M

theorem bounded (E : Type) (rev b : Bool) : ∃ M, Bounded E rev b M := by
  obtain ⟨i,h⟩ := (argumentFormula (E := E)).bounded
  obtain ⟨j,k⟩ := (validFormula (E := E)).bounded
  obtain ⟨n,l⟩ := (trialFormula (E := E) rev b).bounded
  obtain ⟨m,t⟩ := (reportFormula (E := E) b).bounded
  exact ⟨i+j+n+m,fun _ => (h _).trans (by omega),fun _ => (k _).trans (by omega),
    fun _ => (l _).trans (by omega),fun _ => (t _).trans (by omega)⟩

def fee (C M : ℕ) := C+4*M+5

theorem test_spec (m : Bounded E rev b M)
    (a : Demand p (site v) (user v) f (issue rev v) (choice v) P C) (t : Geo.Tag) :
    let z := test p (v,t)
    z.2 ≤ C+2*M+2 ∧ (t.2.2.1 < Cell.length (site v) → (z.1 = true ↔ P t.2.2.1)) := by
  have range := m.range (v,t)
  have eq : valid (v,t) = true ↔ t.2.2.1 < Cell.length (site v) := by simp [valid,site]
  simp only [test,branch,validFormula.value,eq]
  by_cases low : t.2.2.1 < Cell.length (site v)
  · rw [ite_eq_left low]
    obtain ⟨yes,pay⟩ := a.test _ low
    have prep := m.prep (v,t)
    simp only [compute,Cost.bind,argumentFormula.value]
    have low' : (p.test (user v,argument (v,t))).2 ≤ C := pay
    exact ⟨by omega,fun _ => yes⟩
  rw [ite_eq_right low]
  simp only [ret]
  exact ⟨by omega,fun h => (low h).elim⟩

theorem decision_spec (m : Bounded E rev b M) (x : Reply E) :
    let z := decision rev b x
    z.1 = report b ((x.1,trial rev b x.1),x.2) ∧ z.2 ≤ 2*M+2 := by
  have left := m.flags x.1
  have right := m.result ((x.1,trial rev b x.1),x.2)
  simp only [decision,Cost.bind,(trialFormula rev b).value,(reportFormula b).value,ret]
  exact ⟨trivial,by omega⟩

theorem evaluate (m : Bounded E rev b M)
    (a : Demand p (site v) (user v) f (issue rev v) (choice v) P C) (t : Geo.Tag) :
    let y := (observer p rev b).call (v,t)
    y.2 ≤ fee C M ∧ y.1 = report b (((v,t),trial rev b (v,t)),(test p (v,t)).1) ∧
      (t.2.2.1 < Cell.length (site v) → ((test p (v,t)).1 = true ↔ P t.2.2.1)) := by
  obtain ⟨left,a⟩ := test_spec m a t
  obtain ⟨eq,right⟩ := decision_spec m ((v,t),(test p (v,t)).1)
  simp only [observer,run,Cost.bind]
  exact ⟨by unfold fee; omega,eq,a⟩

end GMP.Near.Filter.Inspect

namespace GMP.Near.Filter.Inspect

open GMP.Near.Reps

variable {E : Type} {v : Ticket E} {t : Geo.Tag} {b y z : Bool}
    {u : Index.Plan} {rev : Bool} {c : Bins.Cuts}

theorem fresh_iff (v : Ticket E) (t : Geo.Tag) : fresh (v,t) = true ↔ Timely v.2 t := by
  simp only [fresh,Bool.and_eq_true,decide_eq_true_eq,Timely,mark,slots]

def mask (v : Ticket E) := v.1.1.1.2.1

theorem cold_iff (a : AllCold (site v) c (mask v)) (t : Geo.Tag) :
    cold (v,t) = true ↔ Free (site v) c t.1 := a t.1

theorem allowed_iff (v : Ticket E) (t : Geo.Tag) :
    allowed (v,t) = true ↔
      hue v.2 t.2.2.1 ≠ excluded v ∧ hue v.2 t.2.2.2 ≠ excluded v := by
  simp only [allowed,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,decide_eq_true_eq]
  rfl

theorem differ_iff (v : Ticket E) (t : Geo.Tag) (rev : Bool) :
    differs rev (v,t) = true ↔
      parity (site v) (issue rev v) t.2.2.1 ≠ parity (site v) (issue rev v) t.2.2.2 := by
  have eq (x y : Bool) : x.toNat = y.toNat ↔ x = y := by cases x <;> cases y <;> decide
  simp [differs,parity,site,eq]

theorem edge_flag (a : AllCold (site v) c (mask v)) (u : Index.Plan) (rev : Bool) (t : Geo.Tag) :
    (trial rev false (v,t)).1 = true ↔
      Index.live (permanent (site v) u (Free (site v) c)) v.2 t := by
  simp only [trial,Bool.false_or,Bool.and_eq_true,fresh_iff,cold_iff a]
  rfl

theorem rep_flag (v : Ticket E) (u : Index.Plan) (rev : Bool) (f : Descriptor) (t : Geo.Tag) :
    (trial rev true (v,t)).1 = true ↔ Index.live (transient (site v) u f) v.2 t := by
  simp [trial,fresh_iff,Index.live,transient]

theorem edge_pass (v : Ticket E) (rev : Bool) (t : Geo.Tag) (P : ℕ → Prop) :
    (trial rev false (v,t)).2 = true ↔
      (Index.edgeRule (site v) v.2 (excluded v) (parity (site v) (issue rev v)) P).accepts t := by
  simp only [trial,Bool.false_or,Bool.and_eq_true,allowed_iff,differ_iff,Index.edgeRule,and_assoc]

theorem rep_pass (v : Ticket E) (rev : Bool) (t : Geo.Tag) (h : t.2.2.1 = t.2.2.2) :
    (trial rev true (v,t)).2 = true ↔ hue v.2 t.2.2.1 ≠ excluded v := by
  simp [trial,allowed_iff,h]

theorem edge_choice (t : Geo.Tag) (y z : Bool) :
    choiceOf false t y z ≠ 0 ↔ y = true := by
  cases y <;> cases z <;> simp [choiceOf]

theorem rep_choice (t : Geo.Tag) (y z : Bool) :
    choiceOf true t y z ≠ 0 ↔ y = true ∧ z = true := by
  cases y <;> cases z <;> simp [choiceOf]

end GMP.Near.Filter.Inspect

namespace GMP.Near.Filter.Inspect

open GMP.Near.Reps

variable {E : Type} {v : Ticket E} {t : Geo.Tag} {b y z : Bool}
    {u : Index.Plan} {rev : Bool} {c : Bins.Cuts} {P : ℕ → Prop}
    {p : Pack E} {C M : ℕ} {f : Descriptor}

theorem picked_edge
    {Q : ℕ → Prop} (h : Inference (site v) c (parity (site v) (issue rev v)) Q)
    (cover : ∀ i, Q i → P i)
    (a : Index.Correct (site v) v.2 (permanent (site v) u (Free (site v) c)) t)
    (pass : z = true ↔ P t.2.2.1)
    (yes : choiceOf false t (trial rev false (v,t)).2 z ≠ 0) :
    Eligible (site v) v.2 (excluded v) P
      (choiceOf false t (trial rev false (v,t)).2 z-1) := by
  have ok := (edge_choice ..).mp yes
  obtain ⟨l,r,diff⟩ := (edge_pass v rev t P).mp ok
  have one := (h.edge a.1.2 a.2.1 a.2.2.1 diff).imp (cover _) (cover _)
  rw [choiceOf,ite_eq_left ok]
  split
  next accepted => exact ⟨a.2.1.1,a.2.1.2.1,l,pass.mp accepted⟩
  next no => exact ⟨a.2.2.1.1,a.2.2.1.2.1,r,one.resolve_left (fun k => no (pass.mpr k))⟩

theorem picked_rep (a : Index.Correct (site v) v.2 (transient (site v) u f) t)
    (pass : z = true ↔ P t.2.2.1)
    (yes : choiceOf true t (trial rev true (v,t)).2 z ≠ 0) :
    Eligible (site v) v.2 (excluded v) P
      (choiceOf true t (trial rev true (v,t)).2 z-1) := by
  obtain ⟨ok,accepted⟩ := (rep_choice ..).mp yes
  have l := (rep_pass v rev t (a.2.2.2 rfl)).mp ok
  rw [choiceOf,ite_eq_left ok,ite_eq_left accepted]
  exact ⟨a.2.1.1,a.2.1.2.1,l,pass.mp accepted⟩

theorem edge_observer (m : Bounded E rev false M)
    (d : Demand p (site v) (user v) f (issue rev v) (choice v) P C)
    {Q : ℕ → Prop} (h : Inference (site v) c (parity (site v) (issue rev v)) Q)
    (cover : ∀ i, Q i → P i)
    (a : AllCold (site v) c (mask v)) (u : Index.Plan) :
    (Index.edgeRule (site v) v.2 (excluded v) (parity (site v) (issue rev v)) P).tests
      (site v) v.2 (permanent (site v) u (Free (site v) c)) (observer p rev false) v (fee C M) := by
  intro t
  obtain ⟨price,val,pass⟩ := evaluate m d t
  refine ⟨price,?_,?_⟩
  · rw [val]
    exact edge_flag a u rev t
  intro correct
  rw [val]
  exact ⟨(edge_choice ..).trans (edge_pass v rev t P),picked_edge h cover correct (pass correct.2.1.1)⟩

theorem rep_observer (m : Bounded E rev true M)
    (d : Demand p (site v) (user v) f (issue rev v) (choice v) P C) (u : Index.Plan) :
    (Index.repRule (site v) v.2 (excluded v) P).tests
      (site v) v.2 (transient (site v) u f) (observer p rev true) v (fee C M) := by
  intro t
  obtain ⟨price,val,pass⟩ := evaluate m d t
  refine ⟨price,?_,?_⟩
  · rw [val]
    exact rep_flag v u rev f t
  intro correct
  rw [val]
  have ok := pass correct.2.1.1
  have same := rep_pass v rev t (correct.2.2.2 rfl)
  exact ⟨(rep_choice ..).trans (and_congr same ok),picked_rep correct ok⟩

end GMP.Near.Filter.Inspect
