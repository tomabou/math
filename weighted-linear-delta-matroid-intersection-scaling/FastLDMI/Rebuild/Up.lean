import FastLDMI.Rebuild.Root

/-!
# Compositional upward and downward certificates

The parameter X records all assertions about the reconstructed
subtree. In particular, its old full-rank invariant need not be
re-derived by a new search. The last field discharges those assertions
when the comparison at the boundary is filtered.
-/
open Matrix Finset Sum LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Polar.Table
open Bundle
noncomputable section
variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype I] [DecidableEq I]
  {A B L M : Matrix V V K} {D J : Finset V} {h i k : V}
  {f z : V → K} {a c : K} {P : Rep V K} {x v : H V → K}
  {U R : Change V K} {q r s : V → ℤ} {l : ℤ}
  {S T : Table V K} {X Y : Prop}

structure Up (S T : Table V K) (D : Finset V) (R : Change V K) (X : Prop) : Prop where
  rel : Relation T S D R
  approx : ModSlide T.q S.q R
  finish : Preserves T.q S.q R → X

theorem Up.map (u : Up S T D R X) (f : X → Y) : Up S T D R Y :=
  ⟨u.rel,u.approx,fun e => f (u.finish e)⟩

def compare (T S : Change V K) (D : Finset V) := T * turn K D * S⁻¹

theorem compare_eq (u : Iso U) (T : Change V K) (D : Finset V) :
    compare T U D * U = T * turn K D := by
  rw [compare,Matrix.mul_assoc,nonsing_inv_mul _ u.unit,Matrix.mul_one]

theorem Relation.eq_compare (u : Relation T S D R) (e : Iso S.map) :
    R = compare T.map S.map D := by
  rw [compare,← u.coord,Matrix.mul_assoc,mul_nonsing_inv _ e.unit,Matrix.mul_one]

theorem leaf_inputs (D J : Finset V) (e : D = ∅ ∨ D = univ) :
    (J ∆ D = ∅ ∨ J ∆ D = univ) ↔ (J = ∅ ∨ J = univ) := by
  have f (J : Finset V) (u : J = ∅ ∨ J = univ) :
      J ∆ D = ∅ ∨ J ∆ D = univ := by
    rcases u with rfl|rfl <;> rcases e with rfl|rfl <;> simp
  exact ⟨fun y => twice J D ▸ f _ y,f _⟩

theorem leaf_up (b : Alt B) (a : Alt A) (p : Respects (-q) q A)
    (j : D = ∅ ∨ D = univ) :
    Up (leaf q A) (leaf (flipPrice q D) B) D (compare (slide B) (slide A) D)
      (Respects (-flipPrice q D) (flipPrice q D) B) := by
  have e := slide_preserves a p
  have t := turn_preserves K q D
  constructor
  · refine ⟨fun J => leaf_inputs _ _ j,fun J _ => ?_,compare_eq e.toIso _ _⟩
    change 2 * ∑ i ∈ J ∆ D, change D q i - ∑ i, flipPrice q D i = _
    have f : D ∆ (J ∆ D) = J := by ext; simp only [mem_symmDiff]; tauto
    rw [sum_change,f,flip_sum]
    simp only [cap,leaf,cost]; omega
  · unfold compare
    rw [Matrix.mul_assoc]
    exact (ModSlide.of_preserves (t.mul e.inv)).slide b
  · intro v
    unfold compare at v
    rw [Matrix.mul_assoc] at v
    exact (slide_filter ..).mp (Preserves.left v (t.mul e.inv) rfl).filtered

variable {g : V → I} {F G : Tables g K} {C : Changes g K} {Z : I → Prop}

theorem join_up (y : ∀ i, Up (F i) (G i) (cut g i D) (C i) (Z i)) :
    Up (join g F) (join g G) D (weave g C) (∀ i, Z i) := by
  refine ⟨relate_join fun i => (y i).rel,mod_join fun i => (y i).approx,fun e i => ?_⟩
  have b := (weave_filter g).mp e.filtered i
  rw [join_q,join_q] at b
  exact (y i).finish ⟨(y i).approx.iso,b⟩

theorem merge_up (y : Up (join g F) (join g G) D (weave g C) X)
    (c : ∀ i, Iso (C i)) (old : Preserves (join g F).q (join g F).q U)
    (b : Alt B) (a : Between g B) :
    Up ((join g F).act U) ((join g G).act (slide B)) D
      (slide B * weave g C * U⁻¹)
      (X ∧ Respects (-(join g G).q) (join g G).q B) := by
  refine ⟨y.rel.act _ old.toIso,(y.approx.slide b).right old.inv,fun e => ?_⟩
  have m := Preserves.left e old.inv rfl
  obtain ⟨t,d⟩ := a.descend c m
  exact ⟨y.finish (weave_preserves g t),d⟩

theorem Up.down (y : Up S T D R X) (b : ModAlong T.q k S.q h l R)
    (p : 0 < l) (u : S.Ordinary) (v : (S.rise h l).Good h) :
    Up (S.rise h l) (T.rise k l) D R
      (X ∧ T.Ordinary ∧ (T.rise k l).Good k) := by
  refine ⟨y.rel.rise _ _ _,b.high,fun e => ?_⟩
  have z := b.restore p.le e
  exact ⟨y.finish z.base,y.rel.ordinary z p u,y.rel.good z p u v⟩

theorem Up.basis (y : Up S T D R X) (p : Compatible T.q T.q L) :
    Up S (T.act (Polar.basis L)) D (Polar.basis L * R) X := by
  let U := Polar.basis L
  have f : Relation (T.act U) S D (U * R) := by
    refine ⟨y.rel.inputs,y.rel.cap,?_⟩
    change _ = U * T.map * _
    rw [Matrix.mul_assoc,y.rel.coord,Matrix.mul_assoc]
  exact ⟨f,y.approx.left p,fun v => y.finish (Preserves.right v p.preserves rfl)⟩

end
end FastLDMI.Polar.Table
