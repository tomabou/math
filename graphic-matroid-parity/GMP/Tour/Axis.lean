import GMP.Tour.Points
import GMP.Tour.Indexing

/-!
# Materializing tiles in one direction
-/

namespace GMP.Tour

open GMP.Cost GMP.Reduction.ArrayCode GMP.Shell

def oriented (a : Points) (rev : Bool) (i : ℕ) :=
  Cost.bind (Cost.read a i (0,0)) fun x =>
  branch (ret rev) (fun _ => ret (x.2,x.1)) (fun _ => ret x)

def axisKey (a : Points) (rev : Bool) (i : ℕ) :=
  Cost.bind (oriented a rev i) fun x => ret x.1

def nextStart (a : Points) (rev : Bool) (L n : ℕ) (ids : Array ℕ) (j : ℕ) :=
  branch (Cost.lt j n)
    (fun _ => Cost.bind (Cost.read ids j 0) (axisKey a rev))
    (fun _ => ret L)

def makeTile (a : Points) (rev : Bool) (L n : ℕ) (ids : Array ℕ) (i : ℕ) :=
  Cost.bind (Cost.read ids i 0) fun k =>
  Cost.bind (oriented a rev k) fun x =>
  Cost.bind (Cost.add i 1) fun j =>
  Cost.bind (nextStart a rev L n ids j) fun bound =>
  Cost.bind (Cost.sub bound x.1) fun len =>
  ret (x.1,x.2,len)

def axis (a : Points) (rev : Bool) (L n bits : ℕ) :=
  Cost.bind (Order.indices (axisKey a rev) n bits) fun ids =>
  fill (0,0,0) n (makeTile a rev L n ids)

def arrange (a : Points) (L bits : ℕ) : Run Atlas :=
  Cost.bind (size a) fun n =>
  Cost.bind (axis a false L n bits) fun fwd =>
  Cost.bind (axis a true L n bits) fun bwd =>
  ret (fwd,bwd)

section Syntax

variable {F E : Type} [Field F] [DecidableEq F] {a : E → Points}
  {rev : E → Bool} {L n bits : E → ℕ}

theorem readAxis : ReadDigit F (fun z : Points × Bool => axisKey z.1 z.2) := by
  dsimp only [ReadDigit]
  certify_cost

abbrev TileArgs := Points × Bool × ℕ × ℕ × Array ℕ

theorem readTile : Reads F (fun z : TileArgs => makeTile z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) := by
  dsimp only [Reads]
  certify_cost

theorem checkedAxis (ha : View F a) (hr : View F rev) (hl : View F L)
    (hn : View F n) (hb : View F bits) :
    Checked F (fun z => keep z (axis (a z) (rev z) (L z) (n z) (bits z))) := by
  have first := Order.checkedIndices (readAxis.focus (.pair ha hr)) hn hb
  have v : View F (fun z : E × Array ℕ => (a z.1,rev z.1,L z.1,n z.1,z.2)) :=
    .pair (.comp (.fst .arg) ha) (.pair (.comp (.fst .arg) hr)
      (.pair (.comp (.fst .arg) hl) (.pair (.comp (.fst .arg) hn) (.snd .arg))))
  have second := checkedFill (.comp (.fst .arg) hn)
    (.lit (.pair .index (.pair .index .index)) (0,0,0)) (readTile.focus v)
  exact .pipe first (.output second (.split .fst .arg))

theorem checkedArrange (ha : View F a) (hl : View F L) (hb : View F bits) :
    Checked F (fun z => keep z (arrange (a z) (L z) (bits z))) := by
  unfold arrange
  apply letKeep
  · exact .size ha
  have first := checkedAxis (E := E × ℕ) (.comp (.fst .arg) ha) (.lit .bit false)
    (.comp (.fst .arg) hl) (.snd .arg) (.comp (.fst .arg) hb)
  have second := checkedAxis (E := (E × ℕ) × Table) (.comp (.fst (.fst .arg)) ha)
    (.lit .bit true) (.comp (.fst (.fst .arg)) hl) (.snd (.fst .arg))
    (.comp (.fst (.fst .arg)) hb)
  exact .pipe first (.pipe second (.value (.comp .assoc (.split .fst .arg))))

end Syntax

theorem oriented_eq (a : Points) (rev : Bool) (i : ℕ) :
    oriented a rev i = (point a rev i,3) := by cases rev <;> rfl

theorem axisKey_eq (a : Points) (rev : Bool) (i : ℕ) :
    axisKey a rev i = ((point a rev i).1,4) := by cases rev <;> rfl

theorem nextStart_spec (a : Points) (rev : Bool) (L n : ℕ) (ids : Array ℕ) (j : ℕ) :
    let z := nextStart a rev L n ids j
    z.1 = (if j < n then (point a rev (load ids j)).1 else L) ∧ z.2 ≤ 8 := by
  by_cases lt : j < n <;>
    simp [nextStart,branch,Cost.lt,lt,Cost.bind,Cost.read,axisKey_eq,ret,load]

theorem makeTile_spec (a : Points) (rev : Bool) (L n : ℕ) (ids : Array ℕ) (i : ℕ) :
    let t := point a rev (load ids i)
    let u := if i+1 < n then (point a rev (load ids (i+1))).1 else L
    let z := makeTile a rev L n ids i
    z.1 = (t.1,t.2,u-t.1) ∧ z.2 ≤ 19 := by
  obtain ⟨eq,price⟩ := nextStart_spec a rev L n ids (i+1)
  simp only [makeTile,Cost.bind,Cost.read,oriented_eq,Cost.add,Cost.sub,ret,eq,load]
  exact ⟨trivial,by omega⟩

structure Axis (a : Points) (rev : Bool) (L : ℕ) (ids : Array ℕ) (p : Table) : Prop where
  order : Order.Indexing (axisKey a rev) a.size ids
  size : p.size = a.size
  entry : ∀ i < a.size, tile p i = (makeTile a rev L a.size ids i).1

variable {a : Points} {rev : Bool} {L bits : ℕ}

theorem axis_spec {f : ℕ → ℕ} (h : Samples L f a rev) (small : L ≤ 2^bits) :
    let z := axis a rev L a.size bits
    (∃ ids, Axis a rev L ids z.1) ∧
    z.2 ≤ 10+33*a.size+bits*(42+42*a.size) := by
  have price (i) (_ : i < a.size) : (axisKey a rev i).2 ≤ 4 := by rw [axisKey_eq]
  have fit (i) (hi : i < a.size) : (axisKey a rev i).1 < 2^bits :=
    (axisKey_eq a rev i ▸ (h.bound _ hi).trans_le small)
  let s := Order.indices (axisKey a rev) a.size bits
  obtain ⟨ord,c₀⟩ := Order.indices_spec price fit
  obtain ⟨sz,ok,c₁⟩ := fill_spec (n := a.size) (0,0,0)
    (fun i _ => (makeTile_spec a rev L a.size s.1 i).2)
  refine ⟨⟨s.1,ord,sz,?_⟩,?_⟩
  · intro i hi
    change tile (fill (0,0,0) a.size (makeTile a rev L a.size s.1)).1 i = _
    rw [tile,ok _ hi]
    rfl
  · change s.2 ≤ _ at c₀
    rw [show a.size*(2*4+34) = 42*a.size by omega] at c₀
    change s.2+(fill (0,0,0) a.size (makeTile a rev L a.size s.1)).2+1 ≤ _
    omega

end GMP.Tour
