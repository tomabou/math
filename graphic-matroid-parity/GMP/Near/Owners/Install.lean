import GMP.Near.Owners.Start

/-!
# Replacing the temporary dictionary at a numerical epoch

Permanent edge records, palette, minima and old classes survive.
The old cut mask and temporary dictionary are discarded.
-/

namespace GMP.Near.Owners.Epoch

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode GMP.Near.Micro GMP.Near.Fixed
open GMP.Near.Reps
open GMP.Near.Index (Plan)
open GMP.Near.Bins (Cuts Snapshot)

variable {E : Type}

abbrev Input (E : Type) := Prime.Env E × Tile
abbrev Buffer (E : Type) := Input E × Sparse × Geo.Shelf
abbrev Save := Sparse × Sparse × Geo.Shelf

def fill (k : ℕ) := Fixed.both Cell.Mark.run
  (fun v : Cell.Mark.Input => (allocate (Filter.repSize k)).run v.1)

theorem checkedFill (k : ℕ) : Checked Bit (fun v => keep v (fill k v)) :=
  Fixed.checkedBoth Cell.Mark.checked (Fixed.checkedLeft (allocate _).checked)

def replace (v : Tile) (m : Sparse) (z : Geo.Shelf) : Tile :=
  ((colors v,palette v,cache v,edges v,z),m)

def finish (v : Tile) (m : Sparse) (z : Run Geo.Shelf) : Run Tile := (replace v m z.1,z.2)

def sink (p : Filter.Pack E) := Index.one (Filter.Insert.writer Filter.period p) true

def submit (p : Filter.Pack E) (v : Buffer E) :=
  let y := Prime.run (sink p) ((v.1.1,palette v.1.2,cache v.1.2),v.2.2)
  finish v.1.2 v.2.1 y

theorem checkedSubmit (p : Filter.Pack E) :
    Checked Bit (fun v => keep v.1.1 (submit p v)) := by
  have pre : Move Bit (fun v : Buffer E =>
      ((v.2.1,colors v.1.2,edges v.1.2),(v.1.1,palette v.1.2,cache v.1.2),v.2.2)) := by
    unfold colors edges palette cache
    certify_cost
  have post : Move Bit (fun v : Save × Prime.Job E × Geo.Shelf =>
      (v.2.1.1,(v.1.2.1,v.2.1.2.1,v.2.1.2.2,v.1.2.2,v.2.2),v.1.1)) := by
    certify_cost
  exact .output (.input pre (.frame (Prime.checked (sink p)))) post

def run (p : Filter.Pack E) (v : Input E) :=
  Cost.bind (fill p.k v.1.1) fun z => submit p (v,z)

theorem checked (p : Filter.Pack E) : Checked Bit (fun v => keep v.1 (run p v)) :=
  .pipe (Fixed.checkedLeft (Fixed.checkedLeft (checkedFill p.k))) (checkedSubmit p)

end GMP.Near.Owners.Epoch

/-!
# The new representative index and its space invariant
-/

namespace GMP.Near.Owners.Epoch

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode GMP.Near.Micro GMP.Near.Fixed
open GMP.Near.Reps
open GMP.Near.Index (Plan)
open GMP.Near.Bins (Cuts Snapshot)

structure Constants where
  push : ℕ
  channel : ℕ
  setup : ℕ
  degree : ℕ
  mark : ℕ → ℕ
  reserve : ℕ
  power : ℕ

structure Costs (E : Type) (k : ℕ) (r : Constants) : Prop where
  grow : Index.Grow.Bounds (Prime.Env E) r.push
  encode : Filter.Insert.Bounds Filter.period E r.channel
  setup : Prime.Bounds E r.setup r.degree
  poly : Poly id r.mark
  mark : ∀ x, (Cell.Mark.run x).2 ≤ r.mark (Cell.Mark.height x)*(Cell.Mark.total x+1)
  reserve : ∀ d, ((allocate (Filter.repSize k)).run d).2 ≤ r.reserve*(depth d+1)^r.power

theorem costs (E : Type) (k : ℕ) : ∃ r, Costs E k r := by
  obtain ⟨A,a⟩ := Index.Grow.bounded (Prime.Env E)
  obtain ⟨B,b⟩ := Filter.Insert.bounded Filter.period E
  obtain ⟨C,D,c⟩ := Prime.bounded E
  obtain ⟨Q,p,q⟩ := Cell.Mark.time
  obtain ⟨R,P,z⟩ := (allocate (Filter.repSize k)).time
  exact ⟨⟨A,B,C,D,Q,R,P⟩,a,b,c,p,q,z⟩

def batch (r : Constants) (u : Plan) (C : ℕ) (v : Cell.Shape) :=
  Prime.price (Index.Grow.price u r.push (Filter.Insert.fee C r.channel)+1) r.setup r.degree v.1

variable {E : Type} {r : Constants} {d : Cell.Chart} {l u : Plan} {v : Tile}
  {c c' : Cuts} {S : Snapshot E} {f : Filter.Descriptor} {p : Filter.Pack E} {e : E}
  {C : ℕ}

def active (d : Cell.Chart) (u : Plan) (f : Filter.Descriptor) :=
  Index.solo d (Filter.transient d u f)

theorem space (h : Cell.Proper d) (z : Dormant d c S l v) (short : c'.size ≤ d.1.2)
    (eq : u.dim = dimension (Filter.repSize p.k) d.1) (f : Filter.Descriptor) :
    (active d u f).reserve (palette v) (Geo.empty u.dim)
      (slots d v + Prime.extra d c') 0 := by
  have ex : u.dim.Exact := by rw [eq]; exact Geo.Dim.canonical _ _
  have le : slots d v ≤ queue d :=
    Nat.mul_le_mul_right _ ((z.classes.debt_le d.1.1).trans (Nat.le_add_right _ _))
  have total : slots d v + Prime.extra d c' ≤ u.dim.space := by
    rw [eq]
    exact (Nat.add_le_add_right le _).trans (combined h short)
  exact Index.Kept.empty d _ (Filter.transient d u f) ex total

def Success (d : Cell.Chart) (c : Cuts) (v : Tile) (u : Plan) (f : Filter.Descriptor)
    (B : ℕ) (z : Run Geo.Shelf) :=
  ∃ b, Cache d (palette v) (cache v) (Requested d c)
      (mergeReports (Index.soloReports false (edges v)) (Index.soloReports true z.1)) ∧
    Index.Kept d (palette v) (Filter.transient d u f) z.1 (slots d v) b ∧
    z.2+b ≤ 0+B*(Cell.amount d c+1)

theorem success (a : Costs E p.k r) (h : Cell.Proper d) (z : Dormant d c S l v)
    (short : c'.size ≤ d.1.2) (eq : u.dim = dimension (Filter.repSize p.k) d.1)
    (w : Index.Writes u) (enc : Filter.Encoding p d e f C) :
    Success d c' v u f (batch r u C d.1)
      (Prime.run (sink p) (Prime.job d c' e (palette v) (cache v),Geo.empty u.dim)) := by
  have k : u.dim.k = Filter.repSize p.k := by rw [eq]; rfl
  have ready := Filter.Insert.encodes (v := (d,c')) a.encode rfl k enc
  have law := Index.one_law a.grow ready w
  exact Prime.spec (s := Geo.empty u.dim) (t := slots d v) a.setup h law
    (fun _ _ => rfl) z.state.1 z.state.2.1 (space (p := p) h z short eq f)

end GMP.Near.Owners.Epoch

namespace GMP.Near.Owners.Epoch

open GMP.Cost GMP.Near.Reps
open GMP.Near.Index (Plan)
open GMP.Near.Bins (Cuts Snapshot)

variable {E : Type} {r : Constants} {d : Cell.Chart} {l u : Plan} {v : Tile}
  {c c' : Cuts} {S : Snapshot E} {f : Filter.Descriptor} {p : Filter.Pack E} {e : E}
  {C : ℕ}

theorem accept {q : Run Geo.Shelf} {B : ℕ} {m : Sparse}
    (z : Dormant d c S l v) (ref : Bins.Refines c c')
    (col : Filter.AllCold d c' m) (h : Success d c' v u f B q) (F : ℕ) :
    let y := finish v m q
    Present d c' S l u f y.1 ∧
      y.2+credit d l u F y.1 ≤ balance d l F v+B*(Cell.amount d c'+1) := by
  obtain ⟨b,new,kept,paid⟩ := h
  have left : Index.Kept d (palette v) (fixed d c l) (edges v) (slots d v) (owed d l v) :=
    z.state.2.2
  have still : Index.Kept d (palette v) (fixed d c' l) (edges v) (slots d v) (owed d l v) :=
    left.restrict (P := Free d c') (fun _ low => Cell.Cold.before low ref)
  have g : Common d c' S (replace v m q.1) := ⟨col,z.classes,z.refine⟩
  obtain ⟨done,cost⟩ := Present.make (l := l) (u := u) (f := f) (b := owed d l v+b) g
    ⟨z.state.1,new,_,_,still,kept,rfl⟩
  refine ⟨done,?_⟩
  change q.2+(owed d l (replace v m q.1) + temporary d u (replace v m q.1)+F*debt d v) ≤
    owed d l v+F*debt d v+B*(Cell.amount d c'+1)
  omega

def charge (r : Constants) (u : Plan) (C : ℕ) (v : Cell.Shape) :=
  r.mark v.1*(v.1+1)+r.reserve*(v.1+1)^r.power+3+
    batch r u C v*((2*v.1+1)^4+1)

theorem amount (d : Cell.Chart) (c : Cuts) :
    Cell.amount d c+1 ≤ ((2*d.1.1+1)^4+1)*(c.size+1)^4 := by
  rw [Nat.add_mul,Nat.mul_comm _ ((c.size+1)^4),one_mul]
  exact Nat.add_le_add (Cell.Mark.amount_le d c) (Nat.one_le_pow _ _ (Nat.succ_pos _))

theorem marks (d : Cell.Chart) (c : Cuts) :
    Cell.Mark.total (d,c)+1 ≤ (d.1.1+1)*(c.size+1)^4 := by
  have h : c.size+1 ≤ (c.size+1)^4 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos c.size) (by decide : 1 ≤ 4)
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ h)
  change c.size*d.1.1+1 ≤ _
  rw [Nat.mul_comm,Nat.mul_succ,Nat.succ_mul]
  omega

theorem payment {a b z t M N P Q R K y L : ℕ} (w : 1 ≤ K)
    (x : a ≤ M*t) (reserve : b ≤ N)
    (js : t ≤ P*K) (am : z ≤ Q*K)
    (total : y ≤ L+R*z) :
    a+(b+0+1)+1+y+1 ≤ L+(M*P+N+3+R*Q)*K := by
  have first := x.trans (Nat.mul_le_mul_left M js)
  have second := total.trans (Nat.add_le_add_left (Nat.mul_le_mul_left R am) L)
  have b' := reserve.trans (Nat.le_mul_of_pos_right N w)
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.mul_assoc M,Nat.mul_assoc R]
  omega

end GMP.Near.Owners.Epoch

namespace GMP.Near.Owners.Epoch

open GMP.Cost GMP.Near.Reps
open GMP.Near.Index (Plan)
open GMP.Near.Bins (Cuts Snapshot)

variable {E : Type} {r : Constants} {d : Cell.Chart} {l u : Plan} {v : Tile}
  {c c' : Cuts} {S : Snapshot E} {f : Filter.Descriptor} {p : Filter.Pack E} {e : E}
  {C F : ℕ}

def Done (d : Cell.Chart) (c : Cuts) (v : Tile) (S : Snapshot E)
    (l u : Plan) (f : Filter.Descriptor) (F P : ℕ) (z : Run Tile) :=
  Present d c S l u f z.1 ∧
    z.2+credit d l u F z.1 ≤ balance d l F v+P*(c.size+1)^4

def outcome (v : Tile) (x : Run Sparse) (b : ℕ) (q : Run Geo.Shelf) : Run Tile :=
  (replace v x.1 q.1, x.2+(b+0+1)+1+q.2+1)

theorem packed (z : Dormant d c S l v) (ref : Bins.Refines c c')
    (x : Run Sparse) (b : ℕ) (q : Run Geo.Shelf)
    (col : Filter.AllCold d c' x.1) (h : Success d c' v u f (batch r u C d.1) q)
    (mask : x.2 ≤ r.mark d.1.1*(Cell.Mark.total (d,c')+1))
    (init : b ≤ r.reserve*(d.1.1+1)^r.power) :
    Done d c' v S l u f F (charge r u C d.1) (outcome v x b q) := by
  obtain ⟨ok,pay⟩ := accept z ref col h F
  have total := payment (show 1 ≤ (c'.size+1)^4 from Nat.one_le_pow 4 _ (Nat.succ_pos c'.size))
    mask init (marks d c') (amount d c') pay
  simp only [finish] at total
  refine ⟨ok,?_⟩
  simp only [outcome,charge]
  omega

theorem run_eq (v : Tile) (c : Cuts) (e : E) (p : Filter.Pack E)
    (eq : u.dim = dimension (Filter.repSize p.k) d.1) :
    run p (((d,c),e),v) =
      outcome v (Cell.Mark.run (d,c)) ((allocate (Filter.repSize p.k)).run d).2
        (Prime.run (sink p) (Prime.job d c e (palette v) (cache v),Geo.empty u.dim)) := by
  simp only [run,fill,Fixed.both,Cost.bind,ret,submit,finish,Prime.job,outcome,
    (allocate (Filter.repSize p.k)).value,eq]

theorem spec (a : Costs E p.k r) (h : Cell.Proper d) (z : Dormant d c S l v)
    (ref : Bins.Refines c c') (short : c'.size ≤ d.1.2)
    (eq : u.dim = dimension (Filter.repSize p.k) d.1)
    (w : Index.Writes u) (enc : Filter.Encoding p d e f C) (F : ℕ) :
    Done d c' v S l u f F (charge r u C d.1) (run p (((d,c'),e),v)) := by
  rw [run_eq v c' e p eq]
  exact packed (r := r) (C := C) z ref _ _ _ (Filter.Mask.all h c')
    (success a h z short eq w enc) (a.mark (d,c')) (a.reserve d)

end GMP.Near.Owners.Epoch
