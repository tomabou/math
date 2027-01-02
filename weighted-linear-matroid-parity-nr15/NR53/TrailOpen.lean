import NR53.TrailStep

/-! Adding a pair to the table preserves all distances needed on the projected rows. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Classical
variable {F I V E : Type} [Field F] [Fintype I] [Fintype V] [Fintype E]
  [DecidableEq I] [DecidableEq V] {A B C : Matrix I I F} {c : I → F}
  {j : I} {p s : I → ℤ} {a : I → I} {G : Set I} {d : ℕ}
variable {L : Set V} {D : Trail V} {i k : I}
  {w : I → ℤ} {root : I → I} {u t : ℤ} {m : V → F}
variable {Z : FieldBook F I E V}
namespace FieldBook

section

omit [Fintype I] [Fintype E] [Fintype V] [DecidableEq I] [DecidableEq V] in
theorem fixed_old {x : V} (h : (Z.decorate L d u t m).fixedSite (oldAt x)) :
    Z.fixedSite x := by
  rcases h with r|⟨(_|e),b,w⟩
  · exact Or.inl r
  · cases b <;> cases w
  · exact Or.inr ⟨e,b,Option.some.inj (Option.some.inj w)⟩

variable (q : Z.Projected D s root)
include q

theorem Projected.grow_depth (x : Extended V) (h : (Z.decorate L d u t m).fixedSite x) :
    (Z.cuts.extend L d).depth x = (D.extend L d).depth x := by
  rcases x with _|(_|x)
  · rw [Cuts.depth_head,Trail.depth_head]
  · rw [Cuts.depth_tip,Trail.depth_tip]
  change (Z.cuts.extend L d).depth (oldAt x) = (D.extend L d).depth (oldAt x)
  rw [Cuts.depth_old,Trail.depth_old,q.depth _ (fixed_old h)]

omit q in
theorem from_top (D : Cuts E V) (x : V) (a : Bool) :
    (D.extend L d).dist (if a then some none else none) (oldAt x) =
      D.depth x + if (a = true ↔ x ∈ L) then 0 else (d:ℤ) := by
  rw [Cuts.dist,Fintype.sum_option]
  cases a <;> simp [Cuts.depth,Cuts.extend,oldAt,add_comm]

theorem Projected.grow_dist (x y : Extended V)
    (h : (Z.decorate L d u t m).fixedSite x) (g : (Z.decorate L d u t m).fixedSite y) :
    (Z.cuts.extend L d).dist x y = (D.extend L d).dist x y := by
  have b (x : V) (v : Z.fixedSite x) :
      (Z.cuts.extend L d).dist none (oldAt x) = (D.extend L d).dist none (oldAt x) ∧
      (Z.cuts.extend L d).dist (some none) (oldAt x) = (D.extend L d).dist (some none) (oldAt x) := by
    constructor
    · rw [Trail.center _ (Trail.depth_head _ _ _),Trail.depth_old,← q.depth _ v]
      simpa using (from_top (L:=L) (d:=d) Z.cuts x false)
    · rw [Trail.dist_tip,← q.depth _ v]
      simpa using (from_top (L:=L) (d:=d) Z.cuts x true)
  rcases x with _|(_|x) <;> rcases y with _|(_|y)
  · rw [Trail.self];simp [Cuts.dist]
  · rw [Cuts.dist_wire,Trail.dist_wire]
  · exact (b y (fixed_old g)).1
  · rw [Cuts.swap,Trail.swap,Cuts.dist_wire,Trail.dist_wire]
  · rw [Trail.self];simp [Cuts.dist]
  · exact (b y (fixed_old g)).2
  · rw [Cuts.swap,Trail.swap]; exact (b x (fixed_old h)).1
  · rw [Cuts.swap,Trail.swap]; exact (b x (fixed_old h)).2
  change (Z.cuts.extend L d).dist (oldAt x) (oldAt y) = (D.extend L d).dist (oldAt x) (oldAt y)
  rw [Cuts.dist_old_any,Trail.dist_old,q.dist _ _ (fixed_old h) (fixed_old g)]

end

/-! Local certificate for introducing a new edge. Only actual positions on the full trail enter scalar inequalities. -/
structure OpenSite (Z : FieldBook F I E V) (D : Trail V) (root : I → I) (L : Set V)
    (d : ℕ) (u t : ℤ) (m : V → F) : Prop where
  direction : u = 1 ∨ u = -1
  whole : ∀ i k, root i = root k → (Z.names.first i ∈ L ↔ Z.names.first k ∈ L)
  intact : ∀ e, Z.names.extra e false ∈ L ↔ Z.names.extra e true ∈ L
  closed : ∀ e, ∀ x ∈ Z.cuts.part e, ∀ y ∈ Z.cuts.part e, x ∈ L ↔ y ∈ L
  old : ∀ x y, Z.mat x y ≠ 0 →
    (D.extend L d).dist (oldAt x) (oldAt y) ≤ Z.fee x + Z.fee y
  fresh : ∀ x, m x ≠ 0 → x ∈ L ∧ Z.side x = u ∧ D.depth x + t ≤ Z.fee x

theorem Projected.permitted (h : Z.Projected D s root) (q : Z.OpenSite D root L d u t m) :
    (Z.decorate L d u t m).Projected (D.extend L d) s root := by
  refine ⟨h.realSide,?_,?_,?_,?_,?_,?_,Cuts.nested_extend h.nested q.closed,
    (h.alt.border _).border _,?_,h.grow_depth,h.grow_dist⟩
  · rintro i k a (_|e)
    · simpa [decorate,Names.first,Names.grow,Cuts.extend,oldAt] using q.whole i k a
    simpa [decorate,Names.first,Names.grow,Cuts.extend,oldAt] using h.together i k a e
  · intro i k a
    change (D.extend L d).dist (oldAt (Z.names.first i)) (oldAt (Z.names.first k)) = 0
    rw [Trail.dist_old,h.paired i k a,ite_eq_left (q.whole i k a),add_zero]
  · rintro (_|e)
    · exact q.direction
    exact h.signs e
  · rintro (_|e)
    · rfl
    exact h.across e
  · rintro (_|e)
    · change t + d + -t = (d:ℤ)
      omega
    exact h.raised e
  · rintro (_|e) (_|f)
    · simp [decorate,Names.extra,Names.grow,Cuts.extend,oldAt]
    · simp [decorate,Names.extra,Names.grow,Cuts.extend,oldAt]
    · simpa [decorate,Names.extra,Names.grow,Cuts.extend,oldAt] using q.intact e
    simpa [decorate,Names.extra,Names.grow,Cuts.extend,oldAt] using h.split e f
  · rintro (_|(_|x)) (_|(_|y)) a
    · exact (a rfl).elim
    · change u + -u = 0 ∧ (D.extend L d).dist none (some none) ≤ t + d + -t
      rw [Trail.dist_wire]; omega
    · exact (a rfl).elim
    · change -u + u = 0 ∧ (D.extend L d).dist (some none) none ≤ -t + (t + d)
      rw [Trail.swap,Trail.dist_wire]; omega
    · exact (a rfl).elim
    · obtain ⟨b,c,g⟩ := q.fresh y a
      change -u + Z.side y = 0 ∧
        (D.extend L d).dist (some none) (oldAt y) ≤ -t + Z.fee y
      rw [Trail.dist_tip,ite_eq_left b]; omega
    · exact (a (neg_zero)).elim
    · have v : -m x ≠ 0 := a
      obtain ⟨b,c,g⟩ := q.fresh x (neg_ne_zero.mp v)
      change Z.side x + -u = 0 ∧
        (D.extend L d).dist (oldAt x) (some none) ≤ Z.fee x + -t
      rw [Trail.swap,Trail.dist_tip,ite_eq_left b]; omega
    exact ⟨(h.legal x y a).1,q.old x y a⟩

end FieldBook

end NR53.Phys
