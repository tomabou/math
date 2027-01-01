import FastLDMI.Audit.Dual.Limit

/-!
# A nonincreasing spread reserve for every terminal

A deleted coordinate is reset to zero but subsequent price writes may
still touch that coordinate. Comparing it to *every surviving terminal*
makes the bound apply even to such inactive cells.
-/

open Finset LDMI
namespace FastLDMI.Audit.Dual
open Scaling Numeric Signed

variable {T I K V : Type} {l : Limits} {x y : Snapshot T I} {b : I → ℤ}

structure Reserve (l : Limits) (x : Snapshot T I) : Prop where
  lower : ∀ i, -(l.dual : ℤ) ≤ x.dual i
  length : x.length ≤ l.length
  spread : ∀ i, ∀ j ∈ x.live,
    x.dual i + x.length ≤ x.dual j + 2 * (l.dual : ℤ) + l.length

structure Safe (l : Limits) (x : Snapshot T I) : Prop extends Reserve l x where
  upper : ∀ i, x.dual i ≤ l.top

theorem Safe.cells (h : Safe l x) : Box x.dual l.top :=
  fun i => abs_le.mpr ⟨(neg_le_neg l.top_ge).trans (h.lower i),h.upper i⟩

theorem Safe.start (p : Box x.dual l.dual) (w : x.length ≤ l.length) : Safe l x := by
  refine ⟨⟨fun i => (abs_le.mp (p i)).1,w,?_⟩,
    fun i => (abs_le.mp (p i)).2.trans l.top_ge⟩
  intro i j _
  have a := (abs_le.mp (p i)).2
  have c := (abs_le.mp (p j)).1
  omega

theorem Safe.copy (p : Safe l x) (live : y.live = x.live) (duals : y.dual = x.dual)
    (length : y.length = x.length) : Safe l y := by
  refine ⟨⟨by rw [duals]; exact p.lower,by rw [length]; exact p.length,?_⟩,?_⟩
  · rw [duals,length,live]; exact p.spread
  · rw [duals]; exact p.upper

/-- By feasibility the sum of live prices is no more than two marked
subtotals. When live terminals remain, one of them must have this bound. -/
theorem witness [Fintype I] [DecidableEq T] {R : Finset T → Finset I → Prop}
    (s : Snapshot.Certified R b x) (feasible : ∃ f, R ∅ f) (q : DataBound l b)
    (band : Band l l.rounds x) (pos : x.live.Nonempty) :
    ∃ i ∈ x.live, x.dual i ≤ 2 * l.mass := by
  obtain ⟨f,ok⟩ := feasible
  have upper := s.full f ok
  unfold Snapshot.potential Snapshot.paid at upper
  have lo := (abs_le.mp (band.cost q x.chosen)).1
  have hi := (abs_le.mp (band.cost q f)).2
  have le : (∑ i ∈ x.live, x.dual i) ≤ 2 * l.mass := by
    unfold total at upper
    omega
  by_contra bad
  have z : ∀ i ∈ x.live, 0 ≤ x.dual i := by
    intro i h
    have : ¬ x.dual i ≤ 2 * l.mass := fun k => bad ⟨i,h,k⟩
    have := l.mass_nonneg
    omega
  obtain ⟨i,h⟩ := pos
  exact bad ⟨i,h,(single_le_sum z h).trans le⟩

theorem Reserve.close [Fintype I] [DecidableEq T] {R : Finset T → Finset I → Prop}
    (p : Reserve l x) (s : Snapshot.Certified R b x) (feasible : ∃ f, R ∅ f)
    (q : DataBound l b) (band : Band l l.rounds x) (pos : x.live.Nonempty) :
    Safe l x := by
  obtain ⟨j,hj,v⟩ := witness s feasible q band pos
  refine ⟨p,fun i => ?_⟩
  have := p.spread i j hj
  unfold Limits.top
  omega

variable {B : Tree T V} {d : V → ℕ} {f : Face T I K}

/-- Unless i and j are colocated, the degree-weighted length decrease
pays for the whole increment of i. -/
theorem loss [DecidableEq V] (s : B.Shape) (w : B.Legal d) (i j : T) :
    B.prices d i + ((B.shorten d).lengthSum : ℤ) ≤
      B.prices d j + (B.lengthSum : ℤ) := by
  have e := s.shrink w
  unfold Tree.prices
  by_cases same : B.pos i = B.pos j
  · rw [same]; omega
  have many : B.verts.card ≠ 1 := by
    rintro one
    obtain ⟨v,h⟩ := card_eq_one.mp one
    have a := s.placed i
    have c := s.placed j
    rw [h,mem_singleton] at a c
    exact same (a.trans c.symm)
  have p := Nat.le_mul_of_pos_left (d (B.pos i)) (s.degree_pos many (s.placed i))
  have k := single_le_sum (s:=B.verts) (f:=fun v => B.degree v * d v)
    (fun _ _ => Nat.zero_le _) (s.placed i)
  dsimp only at k
  omega

theorem Reserve.raise [DecidableEq V] (p : Reserve l (f.snap B))
    (s : B.Shape) (w : B.Legal d) :
    Reserve l ((f.raise (B.prices d)).snap (B.shorten d)) := by
  have a := p.lower
  have c := p.length
  have e := p.spread
  simp only [Face.snap] at a c e
  constructor <;> simp only [Face.snap,Face.raise,Chart.priceUp]
  · intro i
    have := a i
    unfold Tree.prices
    omega
  · have := s.shrink w
    omega
  · intro i j hj
    have := e i j hj
    have := loss s w i j
    omega

end FastLDMI.Audit.Dual
