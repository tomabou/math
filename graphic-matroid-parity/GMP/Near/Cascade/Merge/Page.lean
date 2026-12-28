import GMP.Near.Cascade.Merge.Even

/-!
# Packed augmented catalogs

A slice gives its starting offset and length. The page is append-only,
so previously built child slices remain available during every step.
-/

namespace GMP.Near.Cascade.Merge

open GMP.Near.Route GMP.Near.Sample

abbrev Span := ℕ × ℕ
abbrev Source := Frame × Atlas × ℕ × Span × Span

def rows (a : Page) (lo i : ℕ) : Node :=
  if i = 0 then zero else a[lo+(i-1)]?.getD zero

def keysAt (a : Page) (w : Span) := keys (rows a w.1)

def In (a : Page) (w : Span) := w.1+w.2 ≤ a.size

def Extends (a b : Page) := a.size ≤ b.size ∧ ∀ i < a.size, b[i]? = a[i]?

def sizes (x : Source) : Sizes :=
  (length x.2.1 x.2.2.1,x.2.2.2.1.2/2,x.2.2.2.2.2/2)

def streams (x : Source) (a : Page) : Streams :=
  (Cascade.key x.1 x.2.1 x.2.2.1,
    even (keysAt a x.2.2.2.1) x.2.2.2.1.2,
    even (keysAt a x.2.2.2.2) x.2.2.2.2.2)

def count (x : Source) := total (sizes x)

def Available (x : Source) (a : Page) :=
  In a x.2.2.2.1 ∧ In a x.2.2.2.2

def Good (x : Source) (a : Page) :=
  Available x a ∧ monotone (streams x a) (sizes x)

def Filled (x : Source) (a : Page) (w : Span) :=
  In a w ∧ w.2 = count x ∧ Available x a ∧
    Sequence (streams x a) (sizes x) (rows a w.1) w.2

variable {x : Source} {a b c : Page} {i j p r R K : ℕ} {v w : Span}
    {s : Frame} {d : Atlas}

theorem Extends.refl (a : Page) : Extends a a := ⟨le_rfl,fun _ _ => rfl⟩

theorem Extends.push (a : Page) (z : Node) : Extends a (a.push z) := by
  refine ⟨by simp,?_⟩
  intro i lt
  simp [Array.getElem?_push,lt,lt.ne]

theorem Extends.trans (l : Extends a b) (r : Extends b c) : Extends a c :=
  ⟨l.1.trans r.1,fun _ lt => (r.2 _ (lt.trans_le l.1)).trans (l.2 _ lt)⟩

theorem In.later (ok : In a w) (ext : Extends a b) : In b w := ok.trans ext.1

theorem Extends.row (ext : Extends a b) (le : i+j ≤ a.size) :
    rows b i j = rows a i j := by
  unfold rows
  split
  · rfl
  rw [ext.2 _ (by omega)]

theorem Extends.key (ext : Extends a b) (ok : In a w) (lt : i < w.2) :
    keysAt b w i = keysAt a w i := by
  have le : w.1+(i+1) ≤ a.size := (Nat.add_le_add_left lt _).trans ok
  exact congrArg Prod.fst (ext.row le)

theorem Extends.even (ext : Extends a b) (ok : In a w) :
    Merge.even (keysAt b w) w.2 = Merge.even (keysAt a w) w.2 := by
  funext i
  unfold Merge.even
  split
  · exact ext.key ok (by omega)
  rfl

theorem Extends.streams (ext : Extends a b) (ok : Available x a) :
    Merge.streams x b = Merge.streams x a := by
  rw [Merge.streams,Merge.streams,ext.even ok.1,ext.even ok.2]

theorem Available.later (ok : Available x a) (ext : Extends a b) : Available x b :=
  ⟨ok.1.later ext,ok.2.later ext⟩

theorem Filled.later (ok : Filled x a w) (ext : Extends a b) : Filled x b w := by
  obtain ⟨inside,size,ready,seq⟩ := ok
  refine ⟨inside.later ext,size,ready.later ext,?_⟩
  rw [ext.streams ready]
  refine ⟨by rw [ext.row (show w.1+0 ≤ a.size by unfold In at inside; omega),seq.init],?_⟩
  intro i lt
  have atNext : w.1+(i+1) ≤ a.size := (Nat.add_le_add_left lt _).trans inside
  rw [ext.row atNext,ext.row (show w.1+i ≤ a.size by omega)]
  exact seq.step _ lt

theorem Filled.sorted (ok : Filled x a w) : MonotoneKeys (keysAt a w) w.2 :=
  ok.2.2.2.mono

theorem Good.of_children (o : Ordered s R K d) (hr : r < R)
    (left : In a v) (right : In a w) (l : MonotoneKeys (keysAt a v) v.2)
    (q : MonotoneKeys (keysAt a w) w.2) : Good (s,d,r,v,w) a :=
  ⟨⟨left,right⟩,o.monotone hr,even_mono l,even_mono q⟩

end GMP.Near.Cascade.Merge
