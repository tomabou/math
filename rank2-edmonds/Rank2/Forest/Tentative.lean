import Rank2.Forest.Pile

/-!
# Turning a selected local test into a proposal
All points are stored in absolute coordinates. Zero offsets bypass
the addition, so the bound excludes scalar growth off the support.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Micro
open Internal Circuit Transfer Bundle Palette Run Code

variable {A : Wire} {m d h n s : ℕ} {K J T : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {E : Engine d m J} {L : Capacity} {a : A K}
    {P : Palette m J T K} {x : Fin m → K} {z : Fin d → K} {Z : Code A (Point d)}
    {q : Desk A m J T s} {u : Request m J T} {σ : Fin s ↪ Fin m}
    {X : Code A (Point m)}

def position (hd : 15 ≤ d) (Z : Code A (Point d)) (X : Code A (Point m))
    (i j : Fin m) (c : Choice) : Code A (Point m) :=
  .tab fun k =>
    if k = i then .add (.atIdx X k) (.atIdx Z (Fin.castLE hd (c 0))) else
    if k = j then .add (.atIdx X k) (.atIdx Z (Fin.castLE hd (c 1))) else .atIdx X k

theorem position_ok {b : ℕ} (hd : 15 ≤ d) (hz : Cost g Z a z 0 b)
    (hx : Cost g X a x 0 h) (i j : Fin m) (c : Choice) :
    Cost g (position hd Z X i j c) a (x + offset hd z i j c) (m*7) (h+b+3) := by
  rw [show m*7 = Fintype.card (Fin m)*(5+2) by simp]
  refine Cost.table (w := 5) ?_
  intro k
  rw [Pi.add_apply,offset_apply]
  by_cases hi : k = i
  · simp only [hi,↓reduceIte]
    exact (hx.get i).add (hz.get (Fin.castLE hd (c 0)))
  · by_cases hj : k = j
    · subst k
      simp only [hi,↓reduceIte]
      exact (hx.get j).add (hz.get (Fin.castLE hd (c 1)))
    · simp only [hi,hj,↓reduceIte,add_zero]
      exact (hx.get k).weaken (by decide) (by omega)

omit [DecidableEq K] in
theorem position_height {b : ℕ} (hd : 15 ≤ d) (hz : Stage.Bounded g b z)
    (hx : Stage.Bounded g h x) (i j : Fin m) (c : Choice) :
    Stage.Bounded g (h+b+3) (x + offset hd z i j c) := by
  intro k
  rw [Pi.add_apply,offset_apply]
  split
  · exact height_add (hx k) (hz _)
  · split
    · exact height_add (hx k) (hz _)
    · rw [add_zero]
      exact (hx _).trans (by omega)

def Request.job (hd : 15 ≤ d) (Z : Code A (Point d)) (X : Code A (Point m))
    (u : Request m J T) : Job A m J T :=
  ⟨pairMask u.i u.j,[.single u.rule],position hd Z X u.i u.j u.choice⟩

omit [DecidableEq K] in
theorem Request.offer {b : ℕ} {hd : 15 ≤ d}
    (hu : u.Success hd z P) (hz : Stage.Bounded g b z)
    (hx : Stage.Bounded g h x) (hL : h+b+3 ≤ L.point) :
    Offer g L.point P x (pairMask u.i u.j) [.single u.rule]
      (x + offset hd z u.i u.j u.choice) := by
  obtain ⟨S,hS,hs⟩ := hu
  refine ⟨fun i => (position_height hd hz hx _ _ _ i).trans hL,?_,P.moved S,?_,?_⟩
  · intro i hi
    rw [Pi.add_apply,supported _ _ _ _ _ i hi,add_zero]
  · exact ⟨S,by rw [add_sub_cancel_left]; exact hS,rfl⟩
  · simpa using hs

theorem Request.job_ok [Fintype J] (hd : 15 ≤ d) (hu : u.Success hd z P)
    (hq : Loaded g L n q a P x σ) (he : Rated E L) (hz : Alphabet g L Z a z)
    (hx : Stage.Bounded g h x) (hL : h+L.alpha+3 ≤ L.point) :
    Job.Good g L a P x (u.job hd Z q.center) := by
  have hp := position_ok hd (hz.cost le_rfl) hq.desk.center u.i u.j u.choice
  have hw : m*7 ≤ 10*L.rate := by have := he.affordable; omega
  have hh : L.height+L.alpha+3 ≤ L.peak := by
    have hv := he.order
    have ha := he.alpha
    have ht := he.peak_le
    unfold Capacity.chartH Secant.pairH at ht
    omega
  exact ⟨_,hp.run.weaken hw hh,Request.offer hu hz.grid.2 hx hL⟩

theorem Request.volume {hd : 15 ≤ d} (hw : u.rule.weight ≤ 648) :
    1 + count (u.job hd Z X).sites + weight (u.job hd Z X).rules ≤ 656 := by
  simp only [Request.job,weight_cons,Test.weight_single,weight_nil]
  have := pair_count u.i u.j
  omega

end Rank2.Forest.Micro
