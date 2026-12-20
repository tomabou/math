import LDMI.Board

/-! One subdivision, including its dual update. All these functions
are total even away from the invariant. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {c : V → V} {u : Wide V K W} {x i j k h b : V} {P J : Finset V}
set_option linter.unusedSectionVars false

def Wide.divide (u : Wide V K W) (d : Dual V W) (f : Frame V) (c : V → V)
    (P J : Finset V) (b x : V) : Wide V K W where
  A := cleave u.A (d.wing f c b) x (u.m x) (c b) (c (f.mate b))
  a i := if i = c b then u.a x - d.distance (f.source c x) b else
    if i = c (f.mate b) then u.a (u.m x) - d.distance (f.source c (u.m x)) (f.mate b) else u.a i
  m := redirect (f.wide c P J) (d.wing f c b) u.m x (c b) (c (f.mate b))

def Wide.crossing (u : Wide V K W) (w : Sweep V) (d : Dual V W) (f : Frame V) (c : V → V)
    (P J : Finset V) (b : V) :=
  w.pick (fun i => decide (i ∈ ports (f.wide c P J ∩ d.wing f c b) u.m)) b

structure Split (I : Problem V K W) (r : State V K W) (P : Finset V) (c : V → V)
    (J : Finset V) (u : Wide V K W) (b x : V) : Prop extends Board I r P c J u where
  pos : b ∈ r.d.pos
  used : b ∈ P
  fresh : b ∉ J
  port : ports (I.f.wide c P J ∩ r.d.wing I.f c b) u.m = {x}

theorem Board.crossing (g : Board I r P c J u) (w : Sweep V)
    (hb : b ∈ r.d.pos) (hp : b ∈ P) (n : b ∉ J) :
    Split I r P c J u b (u.crossing w r.d I.f c P J b) := by
  have h := g.parity_one hb hp n
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < _ by rw [h]; decide)
  refine ⟨g,hb,hp,n,port_unique h.le ?_⟩
  unfold Wide.crossing
  exact of_decide_eq_true (w.hit (p := fun j => decide (j ∈ ports (I.f.wide c P J ∩ r.d.wing I.f c b) u.m)) b ⟨i,decide_eq_true hi⟩)

namespace Split
variable (g : Split I r P c J u b x)
include g
local notation "β" => c b
local notation "τ" => c (I.f.mate b)
local notation "y" => u.m x
local notation "H" => r.d.wing I.f c b
local notation "D" => r.d.lifted I.f c u.a
local notation "v" => u.divide r.d I.f c P J b x
local notation "D1" => r.d.lifted I.f c (Wide.a v)
local notation "L" => I.f.wide c (r.live I.f) J
local notation "T" => I.f.wide c P J

theorem cut : b ∈ r.d.cuts := r.d.pos_sub g.pos
theorem b_aux : b ∈ I.f.aux I.f.bank := I.f.aux_bud (g.old.lam.bank g.cut)
theorem t_aux : I.f.mate b ∈ I.f.aux I.f.bank := I.f.aux_tip (g.old.lam.bank g.cut)
theorem ne : β ≠ τ := g.mir.inv.injective.ne (g.old.lam.ne g.cut).symm
theorem nb : β ∉ L := g.new_b g.cut g.fresh
theorem nt : τ ∉ L := g.new_t g.cut g.fresh
theorem lb (hi : i ∈ L) : i ≠ β := fun e => g.nb (e ▸ hi)
theorem lt (hi : i ∈ L) : i ≠ τ := fun e => g.nt (e ▸ hi)
theorem before : r.live I.f ⊆ L := I.f.sub_wide ..
theorem both : x ∈ T ∩ H ∧ y ∉ T ∩ H :=
  (g.unique.1.toPaired.port_iff inter_subset_left).mp (by rw [g.port]; simp)
theorem left : x ∈ T := (mem_inter.mp g.both.1).1
theorem right : y ∈ T := g.unique.1.mem g.left
theorem inner : I.f.source c x ∈ r.d.inside b :=
  Dual.mem_wing.mp (mem_inter.mp g.both.1).2
theorem outer : I.f.source c y ∉ r.d.inside b :=
  fun h => g.both.2 (mem_inter.mpr ⟨g.right,Dual.mem_wing.mpr h⟩)

theorem price_b : (v).a β = u.a x - r.d.distance (I.f.source c x) b := if_pos rfl
theorem price_t : (v).a τ = u.a y - r.d.distance (I.f.source c y) (I.f.mate b) := by
  simp [Wide.divide,g.ne.symm]
theorem price_old (hi : i ∈ L) : (v).a i = u.a i := by
  simp [Wide.divide,g.lb hi,g.lt hi]

theorem pair : (v).a β + (v).a τ = -r.d.q b := by
  have h : u.a x + u.a y = r.d.distance (I.f.source c x) (I.f.source c y) :=
    (g.tight.1.edge g.left).2.trans (Dual.lifted_distance ..)
  rw [r.d.symm,g.old.lam.bud_path g.cut g.outer g.inner,r.d.symm b] at h
  rw [g.price_b,g.price_t,g.old.lam.outer_tip g.cut g.outer]
  linarith only [h]

theorem new_alt : Alt (v).A := g.alt.border g.ne ..
theorem e_b (hi : i ∈ L) : (v).A β i = if i ∈ H then 0 else u.A x i :=
  by simp only [Wide.divide,cleave]; exact border_b (g.lb hi) (g.lt hi)
theorem e_t (hi : i ∈ L) : (v).A τ i = if i ∈ H then u.A y i else 0 :=
  by simp only [Wide.divide,cleave]; exact border_t g.ne (g.lb hi) (g.lt hi)
theorem e_old (hi : i ∈ L) (hj : j ∈ L) : (v).A i j = u.A i j :=
  by simp only [Wide.divide,cleave]; exact border_old g.alt (g.lb hi) (g.lt hi) (g.lb hj) (g.lt hj)

theorem left_ok (hi : i ∈ L) (e : Edge (v).A β i) :
    (D1).distance β i ≤ (v).a β + (v).a i := by
  rw [Edge,g.e_b hi] at e
  have n : i ∉ H := fun h => e (if_pos h)
  rw [if_neg n] at e
  have q : (D).distance x i ≤ u.a x + u.a i :=
    g.valid.edge x (g.large g.left) i hi e
  rw [Dual.lifted_distance,r.d.symm,g.old.lam.bud_path g.cut (mt Dual.mem_wing.mpr n)
    g.inner,r.d.symm b,r.d.symm _ b] at q
  rw [Dual.lifted_distance,g.mir.source g.b_aux,g.price_b,g.price_old hi]
  linarith only [q]

theorem right_ok (hi : i ∈ L) (e : Edge (v).A τ i) :
    (D1).distance τ i ≤ (v).a τ + (v).a i := by
  rw [Edge,g.e_t hi] at e
  have n : i ∈ H := by by_contra h; exact e (if_neg h)
  rw [if_pos n] at e
  have q : (D).distance y i ≤ u.a y + u.a i :=
    g.valid.edge y (g.large g.right) i hi e
  rw [Dual.lifted_distance,g.old.lam.bud_path g.cut g.outer (Dual.mem_wing.mp n),
    g.old.lam.tip_path g.cut (Dual.mem_wing.mp n)] at q
  rw [Dual.lifted_distance,g.mir.source g.t_aux,g.price_t,g.price_old hi,
    g.old.lam.outer_tip g.cut g.outer]
  linarith only [q]

theorem new_valid : (D1).Valid (v).A (I.f.wide c (r.live I.f) (insert b J)) := by
  rw [Frame.wide_insert]
  have old : ∀ j ∈ L, ∀ i ∈ insert β (insert τ L), Edge (v).A i j →
      (D1).distance i j ≤ (v).a i + (v).a j := by
    intro j hj i hi e
    simp only [mem_insert] at hi
    rcases hi with eq|eq|hi
    · subst i; exact g.left_ok hj e
    · subst i; exact g.right_ok hj e
    rw [g.price_old hi,g.price_old hj]
    rw [Edge,g.e_old hi hj] at e
    exact g.valid.edge _ hi _ hj e
  refine ⟨g.valid.pos,?_⟩
  intro i hi j hj e
  change (D1).distance i j ≤ (v).a i + (v).a j
  by_cases h : j ∈ L
  · exact old j h i hi e
  by_cases l : i ∈ L
  · rw [Dual.symm,add_comm]; exact old i l j hj (g.new_alt.flip e)
  have neq := g.new_alt.ne e
  have z : (v).A β τ = 0 := by simp only [Wide.divide,cleave]; exact border_bt g.ne
  have zz := g.new_alt.rev z
  unfold Edge at e
  grind
end Split
end LDMI
