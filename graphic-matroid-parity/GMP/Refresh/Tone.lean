import GMP.Refresh.Board
import GMP.Refresh.Compatible

/-!
# Binary functions on the permanent tokens

The argument of a cut is always a permanent token. Using the
station marker for unused token numbers extends equalities to
all natural numbers and makes later pointwise algebra literal.
-/

namespace GMP.Refresh

open GMP.Graphic GMP.Search GMP.Search.Names GMP.Panels.FrozenChart
open GMP.Search.Ordered.Input
open GMP.Panels (FrozenChart)
open UMP.HI Finset Matrix

variable {n m k i j : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
    {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
    {h : FrozenChart G s t k a} {u v : Node n m}
    {rank rank' rot rot' : ℕ → ℕ} {C E : SignalSpace n m}


def clip (n m i : ℕ) := if i < Tour.room n m then i else n

theorem clip_lt (n m i : ℕ) : clip n m i < Tour.room n m := by
  unfold clip
  split
  · assumption
  unfold Tour.room
  omega

theorem clip_ok (lt : i < Tour.room n m) : clip n m i = i := ite_eq_left lt

theorem edgeNo_injective : Function.Injective (edgeNo (n := n) (m := m)) := by
  intro x y eq
  have e : num x = num y := by rw [← edgeNo_num,eq,edgeNo_num]
  rw [← decode_num x,e,decode_num]

def tone (rank : ℕ → ℕ) (x : Node n m) (i : ℕ) : Bit :=
  Tour.cmp false (rank (endsOf x false)) (rank (clip n m i)) +
  Tour.cmp false (rank (endsOf x true)) (rank (clip n m i))

def wave (rank : ℕ → ℕ) (C : SignalSpace n m) (i : ℕ) :=
  ∑ x, C x * tone rank x i

def voice (rank : ℕ → ℕ) (C : SignalSpace n m) (i : ℕ) :=
  decide (wave rank C i ≠ 0)

theorem tone_nonzero (rank : ℕ → ℕ) (x : Node n m) (i : ℕ) :
    decide (tone rank x i ≠ 0) = shade rank (endsOf x false) (endsOf x true) (clip n m i) := by
  rw [tone,Tour.side_bit]
  simp [shade]

theorem tone_cross (l : i < Tour.room n m) (r : j < Tour.room n m) :
    tone rank u i + tone rank u j = Tour.coord rank (endsOf u false) (endsOf u true) i j := by
  rw [tone,tone,clip_ok l,clip_ok r]
  rfl

theorem wave_add (rank : ℕ → ℕ) (C E : SignalSpace n m) :
    wave rank (C+E) = wave rank C + wave rank E := by
  funext i
  simp only [wave,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem voice_add (rank : ℕ → ℕ) (C E : SignalSpace n m) :
    voice rank (C+E) = Four.Scene.add (voice rank C) (voice rank E) := by
  funext i
  rw [voice,wave_add,Pi.add_apply]
  exact (show ∀ x y : Bit, decide (x+y ≠ 0) = (decide (x ≠ 0) ^^ decide (y ≠ 0)) by decide) _ _

theorem voice_zero (rank : ℕ → ℕ) :
    voice rank (0 : SignalSpace n m) = fun _ => false := by
  funext i
  simp [voice,wave]

end GMP.Refresh

namespace GMP.Panels.FrozenChart.Bag

open GMP.Graphic GMP.Search GMP.Search.Names GMP.Refresh
open GMP.Search.Ordered.Input
open GMP.Panels (FrozenChart)
open UMP.HI Finset Matrix

variable {n m k i j : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
    {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
    {h : FrozenChart G s t k a} {u v : Node n m}
    {rank rank' rot rot' : ℕ → ℕ} {C E : SignalSpace n m}

variable (B : h.Bag) {B' : h.Bag}


abbrev Sprig := {x : Node n m // B.basisFlag x = true}

def grove (r : Tour.Realizes G B.activeAt rot rank) : Four.Tree ℕ B.Sprig where
  side x := Refresh.shade rank (endsOf x.val false) (endsOf x.val true) ∘ clip n m
  loc x := endsOf x.val false
  compatible := by
    intro x y ne i
    let e : Branch n m B.activeAt := branch x.property
    let f : Branch n m B.activeAt := branch y.property
    have diff : e ≠ f := fun eq =>
      ne (Subtype.ext (edgeNo_injective (congrArg Subtype.val eq)))
    have left := Tour.arc_lt (n+1) e.property.1 false
    have right := Tour.arc_lt (n+1) f.property.1 false
    simp only [Function.comp_apply,clip_ok (i := endsOf x.val false) left,
      clip_ok (i := endsOf y.val false) right]
    exact Refresh.active r diff (clip n m i)

theorem grove_side (r : Tour.Realizes G B.activeAt rot rank) (x : B.Sprig) (i : ℕ) :
    (B.grove r).side x i = decide (Refresh.tone rank x.val i ≠ 0) :=
  (tone_nonzero _ _ _).symm

end GMP.Panels.FrozenChart.Bag


