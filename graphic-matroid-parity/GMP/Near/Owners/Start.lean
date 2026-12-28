import GMP.Near.Owners.Ask
import GMP.Near.Catalog.Prepare

/-!
# Polynomial preparation of empty dictionaries
-/

namespace GMP.Near.Owners

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode GMP.Near.Micro GMP.Near.Fixed

section Composition

variable {X Y Z : Type} {w : X → ℕ} {v t : Y → ℕ} {f : X → Y} {g : Y → Z}

theorem polyCompose (p : Poly v t) (h : Poly w (fun x => v (f x))) :
    Poly w (fun x => t (f x)) := by
  obtain ⟨C,D,b⟩ := p
  exact ((Poly.const w C).mul ((h.plus 1).power D)).mono (fun x => b (f x))

def follow (p : Code w f) (q : Code v g) (h : Poly w (fun x => v (f x))) :
    Code w (fun x => g (f x)) where
  run x := Cost.bind (p.run x) q.run
  checked := .pipe p.checked (.output (.frame q.checked) (.split .arg .snd))
  value x := by rw [Cost.bind_val,q.value,p.value]
  time := by
    refine ((p.time.add (polyCompose q.time h)).plus 1).mono ?_
    intro x
    rw [Cost.bind_cost,p.value]

end Composition

abbrev depth (d : Cell.Chart) := d.1.1

theorem polyHeight : Poly depth (fun d => height d.1) :=
  ((Poly.param depth).plus 3).times 10

theorem polyWork (k : ℕ) : Poly depth (fun d => (dimension k d.1).work) :=
  ((Poly.const depth k).add polyHeight).add ((polyHeight.plus 2).power k)

def plan (k : ℕ) : Code depth (fun d => dimension k d.1) :=
  follow (f := fun d : Cell.Chart => (k,height d.1)) (v := Geo.planSize) (g := fun x => Geo.Dim.plan x.1 x.2)
    (Code.fixed _ (f := fun d : Cell.Chart => (k,height d.1)) (by fixed_formula))
    Geo.planCode ((Poly.const depth k).add polyHeight)

def allocate (k : ℕ) : Code depth (fun d => Geo.empty (dimension k d.1)) :=
  follow (plan k) Geo.emptyCode (polyWork k)

end GMP.Near.Owners

/-!
# Installing permanent edge records
-/

namespace GMP.Near.Owners.Start

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode GMP.Near.Micro GMP.Near.Fixed
open GMP.Near.Reps
open GMP.Near.Index (Plan)

def edgeLayout := Seed.layout Unit
def writer := Filter.edgeWriter edgeLayout
def sink := Index.one writer false

def insert (x : Cell.Chart × Geo.Shelf) := Seed.run sink ((x.1,()),x.2)
theorem checkedInsert : Checked Bit (fun x => keep x.1 (insert x)) :=
  .output (.input (.split (.save .unit (.lit .unit ())) .arg) (Seed.checked sink)) (.split .fst .arg)

def permanent (d : Cell.Chart) :=
  Cost.bind ((allocate Filter.edgeSize).run d) fun s => insert (d,s)
theorem checkedPermanent : Checked Bit (fun d => keep d (permanent d)) :=
  .pipe (allocate Filter.edgeSize).checked checkedInsert

structure Constants where
  reserve : ℕ
  degree : ℕ
  edge : ℕ
  push : ℕ
  node : ℕ
  exponent : ℕ
  length : ℕ
  update : ℕ
  sweep : ℕ

structure Costs (r : Constants) : Prop where
  reserve : ∀ d, ((allocate Filter.edgeSize).run d).2 ≤ r.reserve*(depth d+1)^r.degree
  edge : ∀ e d (u : Plan) V, edgeLayout.chart e = d → u.dim.k = Filter.edgeSize →
    Index.Encodes writer d (Filter.permanent d u V) e r.edge
  grow : Index.Grow.Bounds (Cell.Chart × Unit) r.push
  paint : Reps.Brush.Bounds edgeLayout Geo.Shelf r.node r.exponent r.length r.update
  sweep : Seed.Bound edgeLayout r.sweep

theorem costs : ∃ r, Costs r := by
  obtain ⟨R,D,a⟩ := (allocate Filter.edgeSize).time
  obtain ⟨i,x⟩ := Filter.edgeBounded edgeLayout
  obtain ⟨k,z⟩ := Index.Grow.bounded (Cell.Chart × Unit)
  obtain ⟨b,c,g,h,w⟩ := Reps.Brush.bounded edgeLayout Geo.Shelf
  obtain ⟨j,y⟩ := Seed.bound edgeLayout
  exact ⟨⟨R,D,i,k,b,c,g,h,j⟩,a,x,z,w,y⟩

def fee (r : Constants) (l : Plan) (v : Cell.Shape) :=
  Reps.Brush.price (Index.Grow.price l r.push r.edge+1) r.node r.exponent r.length r.update v

def price (r : Constants) (l : Plan) (v : Cell.Shape) :=
  r.reserve*(v.1+1)^r.degree + Seed.price (fee r l v) r.sweep + 1

variable {r : Constants} {d : Cell.Chart} {l : Plan}

theorem Costs.law (a : Costs r) (h : Cell.Proper d)
    (eq : l.dim = dimension Filter.edgeSize d.1) (w : Index.Writes l) :
    Color.Law (Cell.length d) (Brush.make edgeLayout sink) (d,())
      (Stored d (resting d Catalog.empty l)) (fee r l d.1) := by
  have k : l.dim.k = Filter.edgeSize := by rw [eq]; rfl
  have enc := a.edge (d,()) d l (Free d Catalog.empty) rfl k
  exact Brush.law a.paint rfl h (Index.one_law a.grow enc w)

theorem space (h : Cell.Proper d)
    (eq : l.dim = dimension Filter.edgeSize d.1) :
    (resting d Catalog.empty l).reserve (Reps.empty (Cell.length d))
      (Geo.empty l.dim) (queue d) 0 := by
  have ex : l.dim.Exact := by rw [eq]; exact Geo.Dim.canonical _ _
  have le : queue d ≤ l.dim.space := by rw [eq]; exact queue_le h
  exact Index.Kept.empty d _ (fixed d Catalog.empty l) ex le

end GMP.Near.Owners.Start

namespace GMP.Near.Owners.Start

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode GMP.Near.Micro GMP.Near.Fixed
open GMP.Near.Reps
open GMP.Near.Index (Plan)

variable {r : Constants} {d : Cell.Chart} {l : Plan}

theorem pay {X Y Z A B n : ℕ} (a : X ≤ A) (b : Y+Z ≤ 0+B*(n+1)) :
    X+Y+1+Z ≤ (A+B+1)*(n+1) := by
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_succ A,one_mul]
  omega

theorem permanent_spec (a : Costs r) (h : Cell.Proper d)
    (eq : l.dim = dimension Filter.edgeSize d.1) (w : Index.Writes l) :
    let z := permanent d
    ∃ b, Stored d (resting d Catalog.empty l) z.1 (moves d) b ∧
      Seed.Fresh z.1 (Cell.length d) ∧ z.2+b ≤ price r l d.1*(Cell.length d+1) := by
  obtain ⟨b,state,fresh,cost⟩ := Seed.spec (t := moves d) (s := Geo.empty l.dim)
    (a.law h eq w) a.sweep (space h eq)
  simp only [permanent,Cost.bind,(allocate Filter.edgeSize).value,← eq,insert]
  exact ⟨b,state,fresh,pay (a.reserve d) cost⟩

def count : Formula Bit Cell.length := by fixed_formula

def classes (d : Cell.Chart) := Cost.bind (count.run d) Color.Initial.run

theorem checkedClasses : Checked Bit (fun d => keep d (classes d)) :=
  .bind count.check (.output (.frame Color.Initial.checked) (.split .arg .snd))

theorem classes_spec (d : Cell.Chart) :
    Color.Initial.SetUp (Cell.length d) (Cell.length d) (classes d).1 := by
  rw [classes,Cost.bind_val,count.value]
  exact Color.Initial.ready _

theorem bounded : ∃ C, ∀ d, (classes d).2 ≤ C*(Cell.length d+1) := by
  obtain ⟨A,p⟩ := count.bounded
  obtain ⟨B,q⟩ := Color.Initial.price
  refine ⟨A+B+1,?_⟩
  intro d
  rw [classes,Cost.bind_cost,count.value,Nat.add_mul,Nat.add_mul,Nat.mul_succ A,one_mul]
  have := p d
  have := q (Cell.length d)
  omega

def blank := Geo.spareCode depth (f := fun d : Cell.Chart => Cell.axisSize d.1) (by fixed_formula)

theorem clean (d : Cell.Chart) : Filter.AllCold d Catalog.empty (blank.run d).1 := by
  rw [blank.value]
  intro i
  have y : Free d Catalog.empty i := by
    rintro _ _ ⟨_,j,lt,_⟩
    exact Nat.not_lt_zero _ lt
  exact iff_of_true (by simp [Cell.cool,Cell.warm]) y

def extras := (allocate 0).both blank

def prepare := Fixed.both classes (Fixed.both permanent extras.run)
theorem checkedPrepare : Checked Bit (fun d => keep d (prepare d)) :=
  Fixed.checkedBoth checkedClasses (Fixed.checkedBoth checkedPermanent extras.checked)

def tile (x : Sparse × Basic × Geo.Shelf × Sparse) : Tile :=
  ((x.1,x.2.1.1,x.2.1.2.1,x.2.1.2.2,x.2.2.1),x.2.2.2)

def run (d : Cell.Chart) := (tile (prepare d).1,(prepare d).2)
theorem checked : Checked Bit (fun d => keep d (run d)) :=
  checkedTrim checkedPrepare (by unfold tile; certify_cost)

end GMP.Near.Owners.Start

/-!
# Initial logical state and amortized price of one owner
-/

namespace GMP.Near.Owners.Start

open GMP.Cost GMP.Near.Micro GMP.Near.Reps
open GMP.Near.Index (Plan)

variable {d : Cell.Chart} {l : Plan} {v : Tile} {b : ℕ} {E : Type}

structure Schedule where
  permanent : Constants
  colors : ℕ
  extra : ℕ
  degree : ℕ

structure Tariff (r : Schedule) : Prop where
  records : Costs r.permanent
  colors : ∀ d, (classes d).2 ≤ r.colors*(Cell.length d+1)
  extra : ∀ d, (extras.run d).2 ≤ r.extra*(depth d+1)^r.degree

theorem tariff : ∃ r, Tariff r := by
  obtain ⟨r,a⟩ := costs
  obtain ⟨C,g⟩ := bounded
  obtain ⟨A,D,p⟩ := extras.time
  exact ⟨⟨r,C,A,D⟩,a,g,p⟩

def charge (r : Schedule) (l : Plan) (F : ℕ) (v : Cell.Shape) :=
  r.colors+price r.permanent l v+r.extra*(v.1+1)^r.degree+4+F*(v.1+2)

theorem dormant (a : Filter.AllCold d Catalog.empty (mask v))
    (s : Color.Initial.SetUp (Cell.length d) (Cell.length d) (colors v))
    (st : Stored d (resting d Catalog.empty l) (basic v) (moves d) b)
    (init : Seed.Fresh (basic v) (Cell.length d)) :
    (∀ S : Bins.Snapshot E, Dormant d Catalog.empty S l v) ∧
      owed d l v ≤ b ∧ debt d v ≤ moves d := by
  have single : ∀ i < Cell.length d, shade v i = i+1 := init
  have cl := s.classes single
  have le : debt d v ≤ moves d := cl.debt_le d.1.1
  have core (S : Bins.Snapshot E) : Common d Catalog.empty S v := by
    refine ⟨a,cl,fun i hi _ => (single i hi).symm ▸ Nat.succ_pos i,?_⟩
    intro i hi j hj _ eq
    have same : i = j := Nat.succ.inj ((single i hi).symm.trans (eq.trans (single j hj)))
    rw [same]
  have trimmed : Stored d (resting d Catalog.empty l) (basic v) (debt d v) b :=
    ⟨st.1,st.2.1,Index.Kept.trim st.2.2 (Nat.mul_le_mul_right _ le)⟩
  exact ⟨fun S => (Dormant.make (core S) trimmed).1,(edge_min (l := l) a trimmed.2.2).2,le⟩

theorem total_cost {X Y Z B L C P G F n h D : ℕ}
    (x : X ≤ C*(n+1)) (y : Y+B ≤ P*(n+1)) (z : Z ≤ G)
    (low : L ≤ B) (debt : D ≤ n*(h+2)) :
    X+(Y+(Z+0+1)+1+0+1)+1+(L+F*D) ≤ (C+P+G+4+F*(h+2))*(n+1) := by
  have first : F*D ≤ F*(h+2)*(n+1) := by
    rw [Nat.mul_assoc,Nat.mul_comm (h+2)]
    exact Nat.mul_le_mul_left _ (debt.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.mul_succ G,Nat.mul_succ 4]
  omega


def initialPack (x : Run Sparse) (y : Run Basic) (z : Run (Geo.Shelf × Sparse)) :=
  (tile (x.1,y.1,z.1),x.2+(y.2+(z.2+0+1)+1+0+1)+1)

def Initial (E : Type) (d : Cell.Chart) (l : Plan) (F A : ℕ) (z : Run Tile) :=
  (∀ S : Bins.Snapshot E, Dormant d Catalog.empty S l z.1) ∧
    z.2+balance d l F z.1 ≤ A*(Cell.length d+1)

theorem packed {r : Schedule} {F : ℕ}
    (x : Run Sparse) (y : Run Basic) (z : Run (Geo.Shelf × Sparse))
    (s : Color.Initial.SetUp (Cell.length d) (Cell.length d) x.1)
    (cold : Filter.AllCold d Catalog.empty z.1.2)
    (cx : x.2 ≤ r.colors*(Cell.length d+1))
    (cz : z.2 ≤ r.extra*(depth d+1)^r.degree)
    (seed : ∃ b, Stored d (resting d Catalog.empty l) y.1 (moves d) b ∧
      Seed.Fresh y.1 (Cell.length d) ∧ y.2+b ≤ price r.permanent l d.1*(Cell.length d+1)) :
    Initial E d l F (charge r l F d.1) (initialPack x y z) := by
  obtain ⟨b,state,fresh,cost⟩ := seed
  obtain ⟨done,low,cap⟩ := dormant (E := E) (v := (initialPack x y z).1) (l := l)
    (b := b) cold s state fresh
  exact ⟨done,total_cost (F := F) cx cost cz low cap⟩

theorem run_eq (d : Cell.Chart) :
    run d = initialPack (classes d) (permanent d) (extras.run d) := by
  simp only [run,prepare,Fixed.both,Cost.bind,ret,initialPack]

theorem extras_clean (d : Cell.Chart) : Filter.AllCold d Catalog.empty (extras.run d).1.2 := by
  simp only [extras,Code.both,Fixed.both,Cost.bind,ret]
  exact clean d

theorem spec {r : Schedule} (a : Tariff r) (h : Cell.Proper d)
    (eq : l.dim = dimension Filter.edgeSize d.1) (w : Index.Writes l) (F : ℕ) :
    Initial E d l F (charge r l F d.1) (run d) := by
  rw [run_eq]
  exact packed (r := r) (classes d) (permanent d) (extras.run d)
    (classes_spec d) (extras_clean d) (a.colors d) (a.extra d) (permanent_spec a.records h eq w)

end GMP.Near.Owners.Start
