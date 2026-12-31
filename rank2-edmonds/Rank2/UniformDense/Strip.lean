import Rank2.UniformDense.Cell

/-! Read the pivot once to compute a cached inverse. Filling a
row subsequently uses multiplications only. -/
set_option autoImplicit false
namespace Rank2.UniformDense
variable {α β : Type} {w w' b b' n k r : ℕ}
open Audit.Dense
variable {K : Type} [Field K] {g : Gauge K} {m p : ℕ}
variable {a a' : Reader K n p} {A : Block n p K} {h h' : K → ℕ}
variable {d : Corner n p}

structure Strip (K : Type) (n p : ℕ) where
  col : Vector K n
  row : Vector K p

/-- The metadata charge in each case is for inspecting and branching
on a tag and reading the two indices. A zero costs two. -/
def left (h : K → ℕ) (a : Reader K n p) (d : Corner n p) (i : Fin n) : Run K :=
  tick 4 <| match d with
    | none => zero h
    | some z => a i z.2

def right (h : K → ℕ) (a : Reader K n p) (d : Corner n p) (u : K) (j : Fin p) : Run K :=
  tick 4 <| match d with
    | none => zero h
    | some z => binary h .mul (a z.1 j) (.step u 2 (h u))

def cached [DecidableEq K] (h : K → ℕ) (a : Reader K n p) (d : Corner n p) : Run K :=
  tick 4 <| match d with
    | none => zero h
    | some z => invert h (a z.1 z.2)

def draw [DecidableEq K] (h : K → ℕ) (a : Reader K n p) (d : Corner n p) : Run (Strip K n p) :=
  pass (cached h a d) fun u =>
    pass (fill (left h a d)) fun xs =>
      pass (fill (right h a d u)) fun ys =>
        .step ⟨xs,ys⟩ 4

def drawW (n p w : ℕ) :=
  w+17+4+(fillW n (w+6)+4+(fillW p (w+18)+4+4))

def factor (A : Block n p K) : Corner n p → K
  | none => 0
  | some z => 1 / A z.1 z.2

structure CorrectStrip (g : Gauge K) (b : ℕ) (A : Block n p K) (d : Corner n p)
    (s : Strip K n p) : Prop where
  col : ∀ i, s.col.get i = column A d i ∧ height g (column A d i) ≤ b+2
  row : ∀ j, s.row.get j = Audit.Dense.row A d j ∧ height g (Audit.Dense.row A d j) ≤ 2*b+6

theorem Reads.left_ok (ha : Reads g a A w b) (d : Corner n p) (i : Fin n) :
    Post (left (height g) a d i) (w+6) (b+2)
      (fun y => y = column A d i ∧ height g (column A d i) ≤ b+2) := by
  cases d with
  | none =>
    have hb := (height_zero g).trans (show 2 ≤ b+2 by omega)
    exact ⟨⟨rfl,hb⟩,by change 4+2 ≤ _;omega,hb⟩
  | some z =>
    have h₀ := (ha.entry i z.2).tick 4
    exact ⟨⟨h₀.val,(ha.low i z.2).trans (by omega)⟩,h₀.work.trans (by omega),
      h₀.peak.trans (by omega)⟩

theorem Reads.right_ok (ha : Reads g a A w b) (d : Corner n p)
    (hu : height g (factor A d) ≤ b+4) (j : Fin p) :
    Post (right (height g) a d (factor A d) j) (w+18) (2*b+6)
      (fun y => y = row A d j ∧ height g (row A d j) ≤ 2*b+6) := by
  cases d with
  | none =>
    have hb := (height_zero g).trans (show 2 ≤ 2*b+6 by omega)
    exact ⟨⟨rfl,hb⟩,by change 4+2 ≤ _;omega,hb⟩
  | some z =>
    let u := factor A (some z)
    have hm : Post (.step u 2 (height g u)) 2 (b+4) (fun y => y=u) := ⟨rfl,le_rfl,hu⟩
    have hv := (binary_ok (g:=g) (ha.entry z.1 j) hm .mul).tick 4
    simp only [Binary.eval] at hv
    have h₀ := ha.low z.1 j
    change height g u ≤ b+4 at hu
    have hb : height g (A z.1 j * u) ≤ 2*b+6 :=
      (Forest.height_mul (ha.low z.1 j) hu).trans (by omega)
    have he : A z.1 j * u = row A (some z) j := by simp [row,u,factor,div_eq_mul_inv]
    exact ⟨⟨hv.val.trans he,he ▸ hb⟩,hv.work.trans (by omega),hv.peak.trans (by omega)⟩

variable [DecidableEq K]

theorem Reads.cached_ok (ha : Reads g a A w b) (d : Corner n p) :
    Post (cached (height g) a d) (w+17) (b+4)
      (fun u => u = factor A d ∧ height g (factor A d) ≤ b+4) := by
  cases d with
  | none =>
    have hb := (height_zero g).trans (show 2 ≤ b+4 by omega)
    exact ⟨⟨rfl,hb⟩,by change 4+2 ≤ _;omega,hb⟩
  | some z =>
    have hu := (invert_ok (ha.entry z.1 z.2) (ha.low z.1 z.2)).tick 4
    have hd := Forest.height_div (height_one g) (ha.low z.1 z.2)
    exact ⟨⟨hu.val,hd.trans (by omega)⟩,hu.work.trans (by omega),hu.peak⟩

theorem Reads.draw_ok (ha : Reads g a A w b) (d : Corner n p) :
    Post (draw (height g) a d) (drawW n p w) (2*b+6) (CorrectStrip g b A d) := by
  unfold draw drawW
  apply Post.mono (b:=max (b+4) (max (b+2) (max (2*b+6) 0))) _ le_rfl (by omega)
  apply (ha.cached_ok d).pass
  rintro _ ⟨rfl,hu⟩
  apply (fill_ok (ha.left_ok d)).pass
  intro xs hxs
  apply (fill_ok (ha.right_ok d hu)).pass
  intro ys hys
  exact ⟨⟨hxs,hys⟩,le_rfl,le_rfl⟩

theorem draw_same (ha : ∀ i j, Same (a i j) (a' i j)) (d : Corner n p) :
    Same (draw h a d) (draw h' a' d) := by
  have hc : Same (cached h a d) (cached h' a' d) := by
    unfold cached
    apply Same.tick
    cases d with
    | none => exact ⟨rfl,rfl⟩
    | some z => exact invert_same (ha z.1 z.2)
  apply hc.pass
  intro u
  apply Same.pass (fill_same _)
  · intro xs
    apply Same.pass (fill_same _)
    · intro ys
      exact ⟨rfl,rfl⟩
    intro j
    unfold right
    apply Same.tick
    cases d with
    | none => exact ⟨rfl,rfl⟩
    | some z =>
      exact binary_same (ha z.1 j)
        (show Same (.step u 2 (h u)) (.step u 2 (h' u)) from ⟨rfl,rfl⟩) .mul
  intro i
  unfold left
  apply Same.tick
  cases d with
  | none => exact ⟨rfl,rfl⟩
  | some z => exact ha i z.2

end Rank2.UniformDense
