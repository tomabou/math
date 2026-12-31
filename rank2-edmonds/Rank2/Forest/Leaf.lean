import Rank2.Forest.Node
import Rank2.Forest.TotalTest

/-!
# Leaf of a variation descent
Only the two sites of a preselected link and the last differing
coordinate are used. The exterior certificate needs a single
precomputed probe column.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Secant
open Internal Circuit Duo Component Micro Transfer Pencil Code

structure Limits (L : Capacity) (h : ℕ) : Prop where
  low : L.alpha ≤ h
  room : h+L.alpha+3 ≤ L.point
  read : 2 ≤ L.limit
  face : facingW L.limit 2 ≤ L.rate
  faceH : facingH L.lazyMax ≤ L.peak
  detect : detectW L.limit 1 ≤ L.rate
  detectH : checkH L.lazyMax ≤ L.peak

def Only {m : ℕ} (B : Support m) (i : Fin m) :=
  B i = true ∧ ∀ j, B j = true → j = i

variable {m n h d : ℕ} {I J T K : Type} [Fintype I] [Field K] {g : Gauge K}
    {P Q : Palette m J T K} {c : J} {N : Node m I} {B : Support m}
    {x y : Fin m → K} {L : Capacity} {j : Fin m} {u : Face m}
    {e : Link m}

theorem only_exists (h : count B = 1) : ∃ j, Only B j := by
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp h
  have he (i) : B i = true ↔ i = j :=
    calc
      _ ↔ i ∈ Finset.univ.filter (fun k => B k) := by simp
      _ ↔ _ := by rw [hj]; simp
  exact ⟨j,(he _).mpr rfl,fun _ => (he _).mp⟩

theorem Only.scale (h : Only B j) (hx : Within B x y) :
    scales (y-x) = (y j - x j) • pin j := by
  rw [pin_eq]
  ext p q
  by_cases he : p = q
  · subst q
    by_cases hp : p.1 = j
    · simp [scales,hp]
    · have hz : B p.1 = false := Bool.eq_false_iff.mpr (fun hh => hp (h.2 _ hh))
      simp [scales,hp,hx _ hz]
  · simp [scales,he]

theorem Diff.found (hd : Diff N c P x Q y) (hj : Only N.axes j) (i : I) :
    Found (N.edge i).tree (probe P c) P.C j 0 := by
  by_contra h
  have hl := hd.left.safe i
  have hr := hd.right.safe i
  have hb := hd.left.live j (N.ax j hj.1)
  obtain ⟨S,hS,hQ⟩ := hd.alignment
  rw [hj.scale hd.within] at hS
  apply hd.distinct i
  rw [← hQ] at hr ⊢
  exact gate_similar h hl.orient hl.live hb hS hr.live

def trialList (e : Link m) (j : Fin m) := side e.tree e.j j

theorem trialLength (e : Link m) (j : Fin m) :
    (trialList e j).length ≤ 10800*2 :=
  (side_length _ _ _).trans ((Nat.mul_le_mul_left _ (pair_count ..)).trans (by decide))

def signal (u : Face m) : Signal m := ⟨u.r,u.j,u.mode⟩

theorem trial_info (h : u ∈ trialList e j) :
    e.sites u.r = true ∧ u.j = j ∧ Inside (pairMask u.i u.s) e.sites := by
  obtain ⟨h,hi,hj⟩ := on_side h
  refine ⟨h.first,hj,fun k hk => ?_⟩
  rcases pair_cases hk with rfl|rfl
  · rw [hi]; exact e.right
  · exact h.near

theorem Diff.wins {z : Fin d → K} (hd : 15 ≤ d) (hz : Function.Injective z)
    (h : Diff N c P x Q y) (hj : Only N.axes j) (i : I) :
    ∃ u ∈ trialList (N.edge i) j, Request.Success hd z P (Face.request c c u) := by
  have he : (N.edge i).sites j = false := Apart.symm (h.apart i) _ hj.1
  apply at_side (U := (N.edge i).tree) (t := 0) (v := 0) hd hz he
  rw [zero_smul,add_zero]
  exact Or.inl (h.found hj i)

variable [DecidableEq K] [Fintype J]
    {A : Wire} {a : A K} {Z : Code A (Point d)} {z : Fin d → K}
    {E : Engine d m J} {q : Desk A m J T (count N.area)}

def solvers (hd : 15 ≤ d) (Z : Code A (Point d)) (c : J)
    (q : Desk A m J T (count N.area)) (j : Fin m) (i : I) : Select A (Face m) :=
  .choose (fun u => attempt hd Z q.base (Face.request c c u)) (trialList (N.edge i) j)

def win (N : Node m I) (j : Fin m) (hd : 15 ≤ d) (z : Fin d → K) (c : J)
    (P : Palette m J T K) (i : I) (u : Face m) :=
  u ∈ trialList (N.edge i) j ∧ Request.Success hd z P (Face.request c c u)

theorem winners (hd : 15 ≤ d) (hE : Rated E L) (hL : Limits L h)
    (hq : Loaded g L n q a P x (points N.area)) (hz : Alphabet g L Z a z)
    (h : Diff N c P x Q y) (hj : Only N.axes j) :
    Selects g (Flow.assured (solvers (N := N) hd Z c q j)) a
      (fun f => ∀ i, win N j hd z c P i (f i)) (Fintype.card I*L.rate) L.peak := by
  classical
  suffices ∀ i, Selects g (solvers (N := N) hd Z c q j i) a (win N j hd z c P i)
      L.rate L.peak by
    simpa using Selects.assured (v := fun _ => L.rate) this
  intro i
  have hb : L.alpha ≤ L.lazyMax := hE.alpha.trans hE.order
  have hh : 2 ≤ L.lazyMax := by
    have := hE.positive
    have := hE.order
    omega
  have hw (u : Face m) : (Face.request (T := T) c c u).rule.weight ≤ 648 := outward_weight _
  have he := Arrives.pick (fun u => Request.Success hd z P (Face.request c c u))
    (fun u _ => attempt_ok hd hq.supplies (hz.cost hb) hL.read hh (hw u)) (h.wins hd hz.grid.1 hj i)
  refine (he.change (Q := fun u b => win N j hd z c P i u ∧ b = a)
    (fun u b h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩)).weaken ?_ hL.faceH
  exact (Nat.mul_le_mul_right _ (trialLength _ _)).trans hL.face

end Rank2.Forest.Secant
