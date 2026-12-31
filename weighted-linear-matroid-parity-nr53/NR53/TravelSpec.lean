import NR53.Travel
import NR53.PreferredScan

/-! Equivalence between the individual array bounds and the
constant-velocity inequalities. Only one endpoint has to be a row. -/
set_option autoImplicit false
namespace NR53.Front
section
open Finset Matrix Skew Skew.Hubs
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} 
  {x : Data F} {a : Desk F} {s : State F H (Fin n)} {i j : Fin n}
  {y : Drive F} {z : MapData F} {A : (startHubs R y).Resolution}
  {g : Guide A} {t : ℕ}
namespace OnRoot
variable (h : OnRoot R y)

include h

omit [DecidableEq F] in
theorem opposite (g : Guide A) (e : g.vec i ⬝ᵥ D.B *ᵥ g.vec j ≠ 0) :
    i.val < y.1.1.1.2 ∨ j.val < y.1.1.1.2 := by
  obtain ⟨q,b⟩ := h.lit.mono
  have u := g.parallel h.lit.color Bool.not_not b
  have m := (u i).cross ((u j).through (D := D) h.data.color Bool.not_not) e
  by_contra! w
  change side (small n y.1.1.1.2) i = !(side (small n y.1.1.1.2) j) at m
  simp [side,not_lt.mpr w.1,not_lt.mpr w.2] at m

variable (m : Shows z g) (v : t ≤ y.2.2.1)
include m v
theorem edge_iff (i j : Fin n) :
    t ≤ edgeLimit y z i.val j.val ↔
      (g.point i ≠ g.point j → g.vec i ⬝ᵥ D.B *ᵥ g.vec j ≠ 0 →
        0 ≤ y.1.2 i + y.1.2 j + (t:ℤ)*(g.velocity i + g.velocity j)) := by
  simp only [edgeLimit,m.pin,Fin.val_inj,m.pulled h.data.mat,m.speed]
  by_cases d : g.point i = g.point j
  · simp [d,v]
  by_cases e : g.vec i ⬝ᵥ D.B *ᵥ g.vec j = 0
  · simp [d,e,v]
  simp only [d,e,↓reduceIte,ne_eq,not_false_eq_true,true_implies]
  exact allowed_iff v ((h.scene.adapted g i j).1 e)
    (by have := g.possible i; have := g.possible j; omega)

theorem base_iff (i : Fin n) :
    t ≤ baseLimit y z i.val ↔
      (D.c ⬝ᵥ g.vec i ≠ 0 → 0 ≤ y.2.1 + y.1.2 i + (t:ℤ)*(-1 + g.velocity i)) := by
  rw [baseLimit,m.source h.data.input,m.speed]
  by_cases e : D.c ⬝ᵥ g.vec i = 0
  · simp [e,v]
  simp only [e,↓reduceIte,ne_eq,not_false_eq_true,true_implies]
  exact allowed_iff v ((h.scene.scalar g i).1 e) (by have := g.possible i; omega)

end OnRoot
end

/-! Cost of computing the maximal simultaneous movement, including
normalization and the search over all possible stopping positions. -/
section
variable {F X : Type} [Field F] [DecidableEq F] {w : X → Drive F} {z : X → MapData F}
  {i j : X → ℕ} {I : Type*}

theorem due_cost (f : Fixed F w) (g : Fixed F z) (a : Fixed F i) :
    Fixed F (fun k => due (w k) (z k) (i k)) :=
  (wide_at_cost g a).branch f.snd.snd.fst
    (.by_test ((rate_cost g a).sameInt (.int (-1))) (f.snd.snd.snd.get a) f.snd.snd.fst)

theorem edge_limit_cost (f : Fixed F w) (g : Fixed F z) (a : Fixed F i) (b : Fixed F j) :
    Fixed F (fun k => edgeLimit (w k) (z k) (i k) (j k)) := by
  have q := f.snd.snd.fst
  have p := f.fst.snd
  exact .by_test ((mark_cost g a).eq (mark_cost g b)) q
    (.by_test (bend_cost f.fst.fst g a b).isZero q
      (q.allowedFor ((p.get a).plus (p.get b)) ((rate_cost g a).plus (rate_cost g b))))

theorem base_limit_cost (f : Fixed F w) (g : Fixed F z) (a : Fixed F i) :
    Fixed F (fun k => baseLimit (w k) (z k) (i k)) := by
  have q := f.snd.snd.fst
  exact .by_test (ray_cost f.fst.fst g a).isZero q
    (q.allowedFor (f.snd.fst.plus (f.fst.snd.get a)) ((Fixed.int (-1)).plus (rate_cost g a)))

theorem at_limit_cost (f : Fixed F w) (g : Fixed F z) (a : Fixed F i) (b : Fixed F j) :
    Fixed F (fun k => atLimit (w k) (z k) (i k) (j k)) := by
  have m := f.fst.fst.fst.snd
  exact .by_test (b.lt m) (edge_limit_cost f g a b)
    (.by_test (b.eq m) (base_limit_cost f g a) (due_cost f g a))

theorem ticks_cost (a : I → Drive F × MapData F) :
    Paid F a (fun i => ticks (a i).1 (a i).2) (fun i => aspect (a i).1.1.1) := by
  have u := Fixed.var (F := F) (X := Drive F × MapData F)
  have n := u.fst.fst.fst.fst.fst
  have m := u.fst.fst.fst.fst.snd.inc (.num 2)
  have d := Fixed.var (F := F) (X := (Drive F × MapData F) × ℕ)
  have s := d.fst.seq m
  have v := at_limit_cost d.fst.fst d.fst.snd (d.snd.quot s) (d.snd.rem s)
  apply Paid.grow (T := fun i => 2 * aspect (a i).1.1.1) _ 2 (by simp)
  apply u.fst.snd.snd.fst.minimum (n.times m) v a
  · intro i; linarith [aspect_bound (a i).1.1.1]
  · intro i
    simp only [aspect]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) (a i).1.1.1.1.1,
      Nat.cast_nonneg (α := ℝ) (a i).1.1.1.1.2]

theorem travel_cost (y : I → Drive F) :
    Paid F y (fun k => travel (y k)) (fun k => aspect (y k).1.1) :=
  (root_cost y).pair ((Paid.input.pair (root_cost y)).seq (ticks_cost _))

end

/-! Uniform one-source event calculation. The returned number is
the largest integer duration for all the constraints on the same scan,
and the earliest event is witnessed at that integer. -/
section
open Finset Matrix Skew Skew.Hubs
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} 
  {x : Data F} {a : Desk F} {s : State F H (Fin n)} {i j : Fin n}
  {y : Drive F} {z : MapData F} {A : (startHubs R y).Resolution}
  {g : Guide A} {t : ℕ}
namespace OnRoot
variable (h : OnRoot R y)

include h

theorem ticks_spec (m : Shows z g) :
    t ≤ ticks y z ↔ t ≤ y.2.2.1 ∧
    g.Safe D.B D.c (evalAt n y.1.2) y.2.1 (fun i => due y z i.val) t := by
  rw [ticks_iff,h.data.length]
  refine and_congr_right fun v => ?_
  constructor
  · intro b
    refine ⟨fun i => (b _ i.isLt).1,fun i => (h.base_iff m v i).mp (b _ i.isLt).2.1,?_⟩
    intro i j d e
    rcases h.opposite g e with l|l
    · have u : g.vec j ⬝ᵥ D.B *ᵥ g.vec i ≠ 0 := by
        rw [D.form.skew]; exact neg_ne_zero.mpr e
      have r := (h.edge_iff m v j i).mp ((b _ j.isLt).2.2 _ l) (Ne.symm d) u
      unfold evalAt
      rwa [add_comm (g.velocity i),add_comm (y.1.2 i)]
    · exact (h.edge_iff m v i j).mp ((b _ i.isLt).2.2 _ l) d e
  · intro u i l
    let a : Fin n := ⟨i,l⟩
    refine ⟨u.1 a,(h.base_iff m v a).mpr (u.2.1 a),?_⟩
    intro j k
    let b : Fin n := ⟨j,k.trans_le h.data.bound⟩
    exact (h.edge_iff m v a b).mpr (u.2.2 a b)

theorem travel_spec [Fintype H] (q : 0 < y.2.2.1) (d : ∀ i : Fin n, 0 < y.2.2.2 i.val) :
    ∃ A : (startHubs R y).Resolution, ∃ g : Guide A,
      Shows (travel y).1 g ∧ Prefer g ∧
      0 < (travel y).2 ∧ (travel y).2 ≤ y.2.2.1 ∧
      (∀ t, t ≤ (travel y).2 ↔ t ≤ y.2.2.1 ∧
        g.Safe D.B D.c (evalAt n y.1.2) y.2.1 (fun i => due y (travel y).1 i.val) t) ∧
      ((travel y).2 = y.2.2.1 ∨
        g.Event D.B D.c (evalAt n y.1.2) y.2.1 (fun i => due y (travel y).1 i.val)
          (travel y).2) := by
  obtain ⟨A,g,m,hp,_⟩ := guided_scan h.lit
  have w := (h.ticks_spec m).mp le_rfl
  refine ⟨A,g,m,hp,(h.ticks_spec m).mpr ⟨q,h.scene.start g ?_⟩,w.1,
    fun _ => h.ticks_spec m,?_⟩
  · intro i
    unfold due
    split_ifs <;> first | exact q | exact d i
  · rcases w.1.eq_or_lt with e|e
    · exact Or.inl e
    · exact Or.inr (h.scene.event g w.2 (fun n => Nat.not_succ_le_self _
        ((h.ticks_spec m).mpr ⟨e,n⟩)))

end OnRoot
end

end NR53.Front
