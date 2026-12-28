import GMP.Near.Registry.Dispatch
import GMP.Press.Tape

/-!
# Two owned arrays of rectangle descriptors

The last genuine rectangle doubles as the spare descriptor. Its
lookup uses the failed-exchange branch, which returns the spare
unchanged. This works even when the level count is one.
-/

namespace GMP.Near.Atlas

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed
open GMP.Reduction.ArrayCode (keep)
open GMP.Near.Pivots (Bundle Origin)
open GMP.Near.Replay (Deck)

variable {k d i j w : ℕ}


abbrev Pair := Pivots.Book × Pivots.Book
abbrev Draft := Array Deck × Array Pair
abbrev Cabinet := Replay.Storage × Replay.Borrow.Storage Pair
abbrev Rest := Replay.Borrow.Storage Pair × Registry.Data
abbrev Store := Replay.Storage × Rest
abbrev Build := Registry.Input × ℕ × Tour.Points
abbrev Work := Build × Registry.Data

def cabinet (s : Store) : Cabinet := (s.1,s.2.1)
def fetchAt (t : Cabinet) (d : ℕ) : Bundle :=
  (Replay.Borrow.fetch t.1 d,Replay.Borrow.fetch t.2 d)

def fetch (s : Store) (d : ℕ) := fetchAt (cabinet s) d

theorem pairCell : Cost.Cell Bit Pair := by
  have token : Cost.Cell Bit Pivots.Token :=
    .scalar (.pair (.pair .index (.pair .index .bit))
      (.pair .index (.pair .index (.pair .index .index))))
  have b : Cost.Cell Bit Pivots.Book := .pair (.ref token) (.ref (.scalar .index))
  exact .pair b b

def blank (_ : Unit) : Run Draft :=
  Pivots.alongside newArray newArray ((),())

def extend (z : Draft × Bundle) : Run Draft :=
  Pivots.alongside appendCell appendCell ((z.1.1,z.2.1),z.1.2,z.2.2)

theorem checkedBlank : Checked Bit blank := by
  have pre : Move Bit (fun x : Unit => (x,x)) := .save .unit .arg
  have res := Checked.input pre
    (Pivots.checkedAlongside (.newArray Replay.deckCell) (.newArray pairCell))
  exact res

theorem checkedExtend : Checked Bit extend := by
  have pre : Move Bit (fun z : Draft × Bundle => ((z.1.1,z.2.1),z.1.2,z.2.2)) :=
    by certify_cost
  have res := Checked.input pre (Pivots.checkedAlongside (.appendCell Replay.deckCell) (.appendCell pairCell))
  exact res

def finish (z : Draft × Bundle) : Cabinet := ((z.1.1,z.2.1),z.1.2,z.2.2)

theorem finishMove : Move Bit finish := by unfold finish; certify_cost

end GMP.Near.Atlas

namespace GMP.Near.Atlas

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed
open GMP.Reduction.ArrayCode (keep)
open GMP.Near.Pivots (Bundle Origin)
open GMP.Near.Replay (Deck)

variable {k d i j w : ℕ}

namespace Parallel

variable {X : Type} {p : X × ℕ → Run Bundle} {n : X → ℕ}


def append (p : X × ℕ → Run Bundle) (i : ℕ) (x : X) (s : Draft) :=
  Cost.bind (p (x,i)) fun t => extend (s,t)

def make (p : X × ℕ → Run Bundle) (n : X → ℕ) (x : X) :=
  Cost.bind (blank ()) fun v => loop (n x) (fun i => append p i x) v

def load (p : X × ℕ → Run Bundle) (n : X → ℕ) (x : X) : Run Cabinet :=
  let v := Fixed.both (make p n) (fun y => p (y,n y)) x
  (finish v.1,v.2)

theorem checked (a : View Bit n) (h : Checked Bit (fun y => keep y (p y))) :
    Checked Bit (fun x => keep x (load p n x)) := by
  have spare := Checked.output (.input (.save .index a) h) (.split .fst .arg)
  have pre : Move Bit (fun v : ℕ × X × Draft => (v.2.2,v.2.1,v.1)) := by certify_cost
  have post : Move Bit (fun v : Draft × (X × ℕ) × Bundle => (v.2.1.1,v.1,v.2.2)) := by
    certify_cost
  have step := Checked.pipe (.output (.input pre (.frame h)) post) (.frame checkedExtend)
  have rep := Reduction.ArrayCode.checkedLoop (body := append p) a step
  have init : Checked Bit (fun x => keep x (make p n x)) :=
    .invoke .unit (.lit .unit ()) checkedBlank rep
  exact checkedTrim (checkedBoth init spare) finishMove

theorem loop_spec (p : X × ℕ → Run Bundle) (x : X) (C : ℕ) (k : ℕ)
    (cost : ∀ i < k, (p (x,i)).2 ≤ C) :
    let y := loop k (fun i => append p i x) (#[],#[])
    y.1.1.size = k ∧ y.1.2.size = k ∧
      (∀ i < k, y.1.1[i]? = some (p (x,i)).1.1 ∧ y.1.2[i]? = some (p (x,i)).1.2) ∧
      y.2 ≤ k*(C+12)+1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨a,b,e,c⟩ := ih (fun i hi => cost i (hi.trans (Nat.lt_succ_self k)))
    have := cost k (Nat.lt_succ_self k)
    simp only [loop_succ,append,Cost.bind,extend,Pivots.alongside,appendCell,
      Reduction.ArrayCode.keep,Array.size_push,a,b,Nat.succ_mul]
    refine ⟨trivial,trivial,?_,by omega⟩
    intro i hi
    rw [Array.getElem?_push,Array.getElem?_push,a,b]
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|lt
    · simp
    simp [lt.ne,(e i lt).1,(e i lt).2]

theorem spec (p : X × ℕ → Run Bundle) (n : X → ℕ) (x : X) (C : ℕ)
    (cost : ∀ i ≤ n x, (p (x,i)).2 ≤ C) :
    let y := load p n x
    (∀ d ≤ n x, fetchAt y.1 d = (p (x,d)).1) ∧ y.2 ≤ (n x+1)*(C+12) := by
  obtain ⟨a,b,f,w⟩ := loop_spec p x C (n x) (fun i hi => cost i hi.le)
  have := cost _ le_rfl
  simp only [load,Fixed.both,finish,make,blank,Pivots.alongside,Cost.bind,newArray,
    Reduction.ArrayCode.keep,ret]
  refine ⟨?_,by rw [Nat.succ_mul]; omega⟩
  intro d hd
  unfold fetchAt Replay.Borrow.fetch
  dsimp only
  rcases hd.eq_or_lt with rfl|lt
  · rw [Array.getElem?_eq_none_iff.mpr a.le,Array.getElem?_eq_none_iff.mpr b.le]
    rfl
  rw [(f d lt).1,(f d lt).2]
  rfl

end Parallel
end GMP.Near.Atlas

/-!
# Form the inverse list once and mount all levels
-/

namespace GMP.Near.Atlas

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed
open GMP.Reduction.ArrayCode (keep)
open GMP.Near.Pivots (Bundle Origin)
open GMP.Near.Replay (Deck)

variable {k d i j w : ℕ}


def count (x : Work) := x.1.1.2.1.2.1
def age (x : Work) := x.1.1.2.1.2.2

abbrev Face := (Work × ℕ) × ℕ
abbrev Reserve := Registry.Tools × Registry.Header × Sparse

def split (z : Face) : Reserve × Registry.Layer :=
  let src := z.1.1.1.1
  let data := z.1.1.2
  let pts := z.1.1.1.2
  ((src.1,src.2.1,data.2),((pts.1,src.2.2.2,pts.2),src.2.2.1,z.2,age z.1.1,z.1.2),data.1)

def join (z : Reserve × Registry.Layer) : Face :=
  let a := z.2.1
  let i := z.1
  let v := a.1
  (((((i.1,i.2.1,a.2.1,v.2.1),v.1,v.2.2),z.2.2,i.2.2),a.2.2.2.2),a.2.2.1)

def calculate (z : Face) := Registry.install (split z).2

def stride (z : Work × ℕ) := count z.1+1
def strideCode : Formula Bit stride := by fixed_formula

def one := Fixed.pass strideCode.run calculate
def all := Parallel.load one count

theorem checkedCalculate : Checked Bit (fun z => keep z (calculate z)) := by
  have f : Move Bit split := by unfold split age; certify_cost
  have g : Move Bit join := by unfold join; certify_cost
  exact checkedFocus f g (fun _ => rfl) Registry.checkedInstall

theorem checkedAll : Checked Bit (fun z => keep z (all z)) :=
  Parallel.checked (by unfold count; certify_cost) (checkedCompute strideCode checkedCalculate)

def step := Fixed.stage (fun x : Build => Registry.build x.1) all
def output (z : Registry.Data × Cabinet) : Store := (z.2.1,z.2.2,z.1)

def prepare (x : Build) : Run Store := (output (step x).1,(step x).2)

theorem checked : Checked Bit (fun x => keep x (prepare x)) :=
  checkedTrim (checkedStage (checkedLeft Registry.checked) checkedAll) (w := output)
    (by unfold output; certify_cost)

end GMP.Near.Atlas

namespace GMP.Near.Atlas

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed
open GMP.Reduction.ArrayCode (keep)
open GMP.Near.Pivots (Bundle Origin)
open GMP.Near.Replay (Deck)

variable {k d i j w : ℕ}


attribute [local irreducible] Registry.install Registry.build Parallel.load

def layer (x : Work) (d : ℕ) := (split ((x,d),count x+1)).2

def Loaded (x : Work) (v : Cabinet) :=
  ∀ d ≤ count x, Registry.Installed (layer x d) (fetchAt v d)

theorem one_spec : ∃ C : ℕ, ∀ x d, Registry.Installed (layer x d) (one (x,d)).1 ∧
    (one (x,d)).2 ≤ C*(age x+1)^3 := by
  obtain ⟨A,b⟩ := strideCode.bounded
  obtain ⟨B,t⟩ := Registry.install_spec
  refine ⟨A+B+1,?_⟩
  intro x d
  have := b (x,d)
  obtain ⟨e,c⟩ := t (layer x d)
  change (Registry.install (layer x d)).2 ≤ B*(age x+1)^3 at c
  have pos : 0 < (age x+1)^3 := pow_pos (Nat.succ_pos _) _
  have := Nat.le_mul_of_pos_right A pos
  change Registry.Installed _ _ ∧ (one (x,d)).2 ≤ _
  simp only [one,Fixed.pass,Cost.bind,strideCode.value,calculate]
  change Registry.Installed _ _ ∧ (strideCode.run (x,d)).2 +
    (Registry.install (layer x d)).2 + 1 ≤ _
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
  exact ⟨e,by omega⟩

theorem all_spec : ∃ C : ℕ, ∀ x, Loaded x (all x).1 ∧
    (all x).2 ≤ C*(count x+1)*(age x+1)^3 := by
  obtain ⟨A,h⟩ := one_spec
  refine ⟨A+12,?_⟩
  intro x
  obtain ⟨ok,fee⟩ := Parallel.spec one count x (A*(age x+1)^3) (fun d _ => (h x d).2)
  refine ⟨fun d hd => ?_,fee.trans ?_⟩
  · rw [all,ok d hd]
    exact (h x d).1
  rw [Nat.mul_comm (A+12),Nat.mul_assoc,Nat.add_mul A 12]
  apply Nat.mul_le_mul_left
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _)) _

structure Built (x : Build) (v : Store) : Prop where
  names : Registry.Ready x.1 v.2.2
  records : Loaded (x,v.2.2) (cabinet v)

theorem prepare_spec : ∃ C : ℕ, ∀ x : Build, Markers.Accurate x.1.1.1 →
    (∀ y, Registry.Filled x.1 y → Registry.Index.Small (x.1.2.1,y)) →
    let k := x.1.2.1.2.1
    let t := x.1.2.1.2.2
    Built x (prepare x).1 ∧
    (prepare x).2 ≤ C*(k+1)*(t+1)^3*(Markers.depth x.1.1.1+1) := by
  obtain ⟨A,a⟩ := Registry.build_spec
  obtain ⟨B,b⟩ := all_spec
  refine ⟨2*A+B+1,?_⟩
  intro x h covered
  obtain ⟨ok,u⟩ := a x.1 h covered
  obtain ⟨logs,z⟩ := b (x,(Registry.build x.1).1)
  dsimp only [count,age] at z
  simp only [prepare,output,step,Fixed.stage,Cost.bind,Reduction.ArrayCode.keep]
  refine ⟨⟨ok,logs⟩,?_⟩
  unfold Registry.length at u
  generalize x.1.2.1.2.1 = k at *
  generalize x.1.2.1.2.2 = t at *
  generalize Markers.depth x.1.1.1 = w at *
  have le : t+1 ≤ (t+1)^3 := by
    simpa using Nat.pow_le_pow_right (show 0 < t+1 by omega) (by decide : 1 ≤ 3)
  have d : A*((k+1)*(2*t)+1) ≤ 2*A*(k+1)*(t+1)^3 := calc
    _ ≤ A*((k+1)*(2*(t+1))) := Nat.mul_le_mul_left _ (by rw [Nat.mul_add 2,Nat.mul_add];omega)
    _ = 2*A*(k+1)*(t+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ le
  have := u.trans (Nat.mul_le_mul_right (w+1) d)
  have := z.trans (Nat.le_mul_of_pos_right _ (show 0 < w+1 by omega))
  have one : 1 ≤ 1*(k+1)*(t+1)^3*(w+1) := Nat.succ_le_of_lt (by positivity)
  simp only [Nat.add_mul] at *
  omega

end GMP.Near.Atlas

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Trail GMP.Panels.Commit
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Library}

open GMP.Near.Markers.Anchors
open GMP.Near.Markers
open GMP.Queries
open Scene.Day

open GMP.Near.Registry
open GMP.Near.Replay (slot_lt)
open GMP.Reduction.ArrayCode (load)

namespace EntryList

variable {T : h.Itinerary} {out : Axis.Tape} {w cap : ℕ} {C : Scene.Day.Cell k}
  {J K : h.Peak} {Z : Positions (Row n m)} {s₀ : Cost.Sparse}
  {β : Fin 2} {R : ℕ → Node n m} {M : Near.Markers.Table}
  {B : h.Bag} {ε : Bool} {ℓ : Tracks.Ledger G}

attribute [local irreducible] FrozenChart.pack FrozenChart.charts

variable {xs ys : Candidates}
attribute [local irreducible] Near.Markers.get

open GMP.Near.Pivots (Bundle Mounted)
variable {p p' : Bundle} {P : Tour.Points} {u v : Near.Registry.Data}
    {T' : h.Itinerary} {B' : h.Bag} {ℓ' : Tracks.Ledger G} {out' : Axis.Tape}

open GMP.Near.Atlas (Store Built fetch)
variable {q q' : Store} {E₀ : h.Printer}


def work (h : FrozenChart G s t k a) (M : Near.Markers.Table) (out : Axis.Tape) (w : ℕ)
    (P : Tour.Points) : Near.Atlas.Build := (source h M out w,n,P)

def Primed (h : FrozenChart G s t k a) (M : Near.Markers.Table) (P : Tour.Points)
    (out : Axis.Tape) (w : ℕ) (q : Store) := Built (work h M out w P) q

theorem Primed.ready (ok : Primed h M P out w q) : Ready (source h M out w) q.2.2 :=
  ok.names

theorem Primed.atLevel (ok : Primed h M P out w q) (hd : d ≤ k) :
    At h P out w d q.2.2 (Near.Atlas.fetch q d) := ok.records d hd

attribute [local irreducible] Near.Atlas.prepare

theorem prepare : ∃ C : ℕ, ∀ {n m k : ℕ} {G : Instance (Fin n) (Fin m)}
    {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
    {h : FrozenChart G s t k a} {L : Library} {R : ℕ → Node n m} {M : Near.Markers.Table},
    Boundary.Prepared h R L M → ∀ out w P,
      let z := Near.Atlas.prepare (work h M out w P)
      Primed h M P out w z.1 ∧
      z.2 ≤ C*(k+1)*(w+1)^3*(Time.width (Tree.capacity n m)+1) := by
  obtain ⟨C,b⟩ := Near.Atlas.prepare_spec
  refine ⟨C,?_⟩
  intro n m k G s t a h L R M p out w P
  rw [← p.limit]
  exact b (work h M out w P) p.valid (fun _ e _ i => valid p e i)

theorem extend (x : E₀.Trace T (ℓ.time*(k+1)) out)
    (y : E₀.Trace T' (ℓ'.time*(k+1)) out')
    (le : ℓ.time ≤ ℓ'.time) (spot : ∀ j < ℓ.time, T.spot j = T'.spot j)
    (rows : ∀ j < ℓ.time, T.rows j = T'.rows j) :
    Extends T T' ℓ.time ℓ'.time out out' := by
  refine ⟨le,spot,rows,?_⟩
  intro j hj d hd
  rw [Axis.lookup,Axis.lookup,x.cell j d hd ((Printer.atDate hd).mpr hj),
    y.cell j d hd ((Printer.atDate hd).mpr (hj.trans_le le)),rows j hj]

theorem primed_prefix (f : T.Travels ε B ℓ) (g : T'.Travels ε B' ℓ')
    (x : E₀.Trace T (ℓ.time*(k+1)) out) (y : E₀.Trace T' (ℓ'.time*(k+1)) out')
    (le : ℓ.time ≤ ℓ'.time) (spot : ∀ j < ℓ.time, T.spot j = T'.spot j)
    (rows : ∀ j < ℓ.time, T.rows j = T'.rows j)
    (a : Primed h M P out ℓ.time q) (b : Primed h M P out' ℓ'.time q') (hd : d ≤ k) :
    Near.Replay.Prefix (Near.Atlas.fetch q d).1.1 (Near.Atlas.fetch q' d).1.1 :=
  prefix_of f (x.recorded f) g (y.recorded g) a.ready b.ready (a.atLevel hd)
    (b.atLevel hd) hd (extend x y le spot rows)

end EntryList
end GMP.Panels.FrozenChart
