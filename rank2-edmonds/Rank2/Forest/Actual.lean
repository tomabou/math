import Rank2.Online.Address
import Rank2.Forest.Badge

/-!
# Actual columns for a bilinear determinant
A successful determinant involving two mixtures needs two linear
scans of actual columns. Candidate input ranks may have increased,
so no proportionality assumption appears here.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Circuit
open scoped Classical

structure StripTest (m p : ℕ) where
  i : Fin m
  j : Fin m
  c : Channel p
  d : Channel p
  mode : Bool

namespace StripTest

variable {m p w h : ℕ} {K : Type} [Field K] {A : Wire}
    {C : Mid m K} {R : EntryTable m p K} {v u : Probe p K}
    {P : Board m p K} {g : Gauge K} {x : A K} {s : StripTest m p}
    {q : Reader A (Key m (Channel p) Unit)} {c d : Channel p}

abbrev Holds (s : StripTest m p) (P : Board m p K) (c d : Channel p) :=
  (outward c d s.i s.j s.mode).value P.read ≠ 0

def Valid (P : Board m p K) (s : StripTest m p) := s.Holds P s.c s.d

def Actual (P : Board m p K) (s : StripTest m p) (t : Fin p × Fin p) :=
  s.Holds P (.inl t.1) (.inl t.2)

def test (s : StripTest m p) (q : Reader A (Key m (Channel p) Unit)) (c d : Channel p) :=
  Branch.nz ((outward c d s.i s.j s.mode).eval q)

def select (q : Reader A (Key m (Channel p) Unit)) (s : StripTest m p) :
    Select A (Fin p × Fin p) :=
  (Flow.choose (fun i => s.test q (.inl i) s.d) (Online.ordered Finset.univ)).bind fun i =>
    (Flow.choose (fun j => s.test q (.inl i) (.inl j)) (Online.ordered Finset.univ)).bind fun j =>
      .label (i,j)

def transform (C : Mid m K) (s : StripTest m p) : Box2 K :=
  if s.mode then Internal.block C s.i s.j * Internal.block C s.j s.j
  else Internal.block C s.i s.j

theorem holds :
    s.Holds P c d ↔ wedge (col (Duo.probe P c) s.i)
      (s.transform P.C * col (Duo.probe P d) s.j) ≠ 0 := by
  unfold Holds transform
  cases s.mode <;> simp only [outward_a,outward_b,Bool.false_eq_true,↓reduceIte,Matrix.mul_assoc]

theorem left_column (he : s.Holds (Board.place C R v u) c d) :
    ∃ i, s.Holds (Board.place C R v u) (.inl i) d := by
  simp only [holds,Board.column] at he ⊢
  by_contra! hz
  apply he
  rw [Board.mixture C R v u c,col_sum,sum_wedge]
  exact Finset.sum_eq_zero fun i _ => by rw [smul_wedge,hz i,mul_zero]

theorem right_column (he : s.Holds (Board.place C R v u) c d) :
    ∃ j, s.Holds (Board.place C R v u) c (.inl j) := by
  simp only [holds,Board.column] at he ⊢
  by_contra! hz
  apply he
  rw [Board.mixture C R v u d,col_sum,Matrix.mul_sum,wedge_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [Matrix.mul_smul,wedge_smul,hz i,mul_zero]

def testW (w : ℕ) := 648*(w+3)+4
def testH (h : ℕ) := 648*(h+7)+2
def cost (p w : ℕ) := 2*p*(testW w+1)

variable [DecidableEq K]

theorem tested (hq : Supplies g q x P.read w h) (s : StripTest m p) (c d : Channel p) :
    Run.Meets ((s.test q c d).run (height g) x) (decide (s.Holds P c d)) (testW w) (testH h) := by
  exact Sum.flag_bound hq (outward_weight _)

theorem selected (hq : Supplies g q x (Board.place C R v u).read w h)
    (hs : s.Valid (Board.place C R v u)) :
    Selects g (s.select q) x (Actual (Board.place C R v u) s) (cost p w) (testH h) := by
  obtain ⟨i,hi⟩ := left_column hs
  have hp : (Online.ordered (Finset.univ : Finset (Fin p))).length = p := by simp
  have ha := Selects.pick (fun i : Fin p => s.Holds (Board.place C R v u) (.inl i) s.d)
    (l := (Online.ordered Finset.univ)) (fun i _ => tested hq s (.inl i) s.d) ⟨i,by simp,hi⟩
  refine (ha.bind (v := p*(testW w+1)) (b := testH h) ?_).weaken
    (by rw [hp,cost]; ring_nf; omega) (by omega)
  rintro i ⟨_,hi⟩
  obtain ⟨j,hj⟩ := right_column hi
  rw [←show (Online.ordered (Finset.univ : Finset (Fin p))).length*(testW w+1) = p*(testW w+1) by rw [hp]]
  exact (Selects.pick (fun j : Fin p => s.Holds (Board.place C R v u) (.inl i) (.inl j))
    (fun j _ => tested hq s (.inl i) (.inl j)) ⟨j,by simp,hj⟩).map fun _ hu => hu.2

end StripTest
end Rank2.Forest
