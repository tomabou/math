import NR53.Rim
import NR53.ClockInvariant

/-! Matching the current top parts to their stacks. The old input
matrix is only used via its single-cell access equation. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
  {a t : ℕ}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}

section

def Loaded (R : Hubs D H) (s p : Fin n → ℤ) (h : Fin n → Pile F)
    (P : H → FamilyOut F (Fin n)) :=
  ∀ k, Shelf s p h (R.hub k) {i | R.ofAxis i = k} (P k)

omit [Fintype U] in
theorem Loaded.shape (v : Loaded R s p h P) (o : ∀ i, s i % 2 = 1) : Shape R p s P :=
  ⟨fun k => by rw [leaves_set]; exact (v k).real o,fun k => (v k).place⟩

omit [Fintype U] in
theorem Loaded.leaves (z : ∀ i, (h i).1 = 0) :
    Loaded R s p h (Wedge.leaves R p s) := by
  intro k
  obtain ⟨i,w⟩ := R.exists_tip k
  exact .flat (R.own _) ⟨R.tip i,w,by rw [← w]; exact R.diff _⟩ (fun _ _ => z _) rfl

def saved (g : Guide E) (p : Fin n → ℤ) (h : Fin n → Pile F)
    (P : H → FamilyOut F (Fin n)) (v : Alt B) : Plate F n :=
  ⟨Wedge.home R,g.coeff,B,v,h,p,fun i => P (R.ofAxis i)⟩

namespace Save
variable (g : Guide E) (b : g.Heads) (v : Alt B)

theorem heads (k) : Wedge.home R k ∈ centers (Wedge.home R) {i | g.toHead i = b} ↔
    g.toHead k = b := by
  have e : g.toHead (Wedge.home R k) = g.toHead k := (g.boss_axis k)
  have d : Wedge.home R (Wedge.home R k) = Wedge.home R k := by simp only [Wedge.home,R.own]
  simp only [centers,Set.mem_ofPred_eq,e,d,and_true]

theorem lower (m : Loaded R s p h P) (i)
    (e : i ∈ centers (saved g p h P v).pin {l | g.toHead l = b}) :
    Shelf s (saved g p h P v).price (saved g p h P v).old i
      ((saved g p h P v).cell i) ((saved g p h P v).parts i) := by
  have f := m (R.ofAxis i)
  rw [by_hub] at f
  have d : R.hub (R.ofAxis i) = i := e.2
  rw [d] at f
  exact f

theorem base (v : Alt B) (m : Shape R p s P) (y : E.full (R.ofAxis b.val))
    (h : Fin n → Pile F) :
    Related (Join (saved g p h P v).parts
      (centers (saved g p h P v).pin {l | g.toHead l = b}))
      (g.born b v P) ((saved g p h P v).expose b.val) := by
  have a : grouped P g.boss b = Join (saved g p h P v).parts
      (centers (saved g p h P v).pin {l | g.toHead l = b}) :=
    by_center R P _ (fun i => by simp only [Set.mem_ofPred_eq,g.boss_axis])
  rw [← a]
  intro w x
  rw [g.born_related b v m y]
  refine exists_congr fun z => and_congr_right fun u => ?_
  obtain ⟨_,_,j⟩ := u
  have o := g.covers m.place b j
  rw [g.local_contract v _ o]
  have t : Wedge.push g.forward ((matrixForm v).C z) =
      Wedge.push ((saved g p h P v).lift b.val) ((matrixForm v).C z) := by
    apply (o.contract _).image_eq
    intro i l
    rw [g.entry,Plate.axis_at,show g.stage.pin i = b.val from congrArg Subtype.val l]
    rfl
  rw [t]; rfl

end Save

end

/-! All nonzero additions to the new pivot at formation are
homogeneous in the side and the price. -/
namespace Save
variable (g : Guide E) (b : g.Heads) (v : Alt B)
  (m : Loaded R s p h P) (o : ∀ i, s i % 2 = 1)
  (u : Wedge.Compatible p s (matrixForm v) (matrixForm D.form))
  (d : ∃ z : ℤ × ℤ, ∀ i, D.c i ≠ 0 → (p i,s i) = z)
  (f : E.full (R.ofAxis b.val)) (clean : NoInside R B)

section

include u d in
theorem homogeneous (i) (a : g.coeff i ≠ 0) :
    p (g.stage.pin i) = p i ∧ s (g.stage.pin i) = s i := by
  obtain ⟨z,w⟩ := d
  rw [Guide.coeff] at a
  split at a
  next y =>
    have e : E.row (R.ofAxis i) i ≠ 0 := fun l => a (by rw [l,zero_div])
    rw [show g.stage.pin i = g.point i from ite_eq_left y.1]
    exact Prod.mk.inj (E.one_grade u.grade neg_neg w y.1 (g.atPin y.1) e)
  · exact (a rfl).elim

include m o u d f clean in
theorem inside :
    (saved g p h P v).Inside s b.val {i | g.toHead i = b} (g.born b v P) := by
  refine ⟨fun i a => (heads g b i).mpr a,?_,?_,?_,?_,?_,base g b v (m.shape o) f h⟩
  · intro k e i y
    have z : Wedge.home R i = k := y
    exact (heads g b i).mp (z.symm ▸ e)
  · have q := g.center b.val
    rw [b.property] at q; exact q
  · intro i a y
    have z := homogeneous g v u d i y
    rw [show g.stage.pin i = b.val from congrArg Subtype.val a] at z
    exact ⟨z.1.le,z.2⟩
  · intro i _ k _ e
    have a : R.hub (R.ofAxis i) = R.hub (R.ofAxis k) := e
    exact clean _ _ (by simpa only [R.own] using congrArg R.ofAxis a)
  · intro i _ k _ e
    exact (u i).lower _ (by rw [matrix_at];exact e)

include m o u d f in
theorem always (t : ℕ) (l : 0 < t) :
    Realizes (stretch p b.val (t:ℤ)) s (g.born b v P)
      (stars F b.val {i | g.toHead i = b}) :=
  real_at (g.born_real b v (m.shape o) f o l u d)
    (g.born_place b v (m.shape o)) (g.held b) (fun i a => (g.growing b f p t i a).symm)

end

/-! Save one frame for every growing part. The old stack and
the member indices are recovered by the constant-time pop operation. -/
section

include m o u d f clean in
theorem push (x : Data F) (data : ∀ i k : Fin n, edge x i.val k.val = B i k)
    (pos : 0 < t) (w : ∀ i, g.toHead i = b →
      h' i = Pile.add (h i) t (Wedge.home R i).val (g.coeff i) x i.val) :
    Shelf s (g.advance p t) h' b.val {i | g.toHead i = b} (g.born b v P) := by
  refine .high (d := saved g p h P v) (g.held _) ?_ pos ?_ ?_ ?_
    (inside g b v m o u d f clean) (lower g b v m)
    (g.born_place b v (m.shape o)) (always g b v m o u d f)
  · obtain ⟨i,e⟩ := g.has_other b
    exact ⟨i.val,e,fun l => i.property ((congrArg Subtype.val e).trans l.symm)⟩
  · intro i y; rw [w _ y]; rfl
  · intro i y; exact (g.growing b f p t i y).symm
  · constructor
    · intro i y; rw [w i y]; exact Nat.succ_pos _
    · intro i y; rw [w i y]; exact Pile.previous .. 
    · intro i y; rw [w i y,Pile.top_add]; rfl
    · intro i y; rw [w i y,Pile.top_add]; rfl
    · intro i y k _; rw [w i y,Pile.top_add]; exact data _ _

end

end Save

/-! Parts with no internal contacts require no local contraction.
This applies to an entire old branch, including all its real terms. -/
section

theorem no_contact {x : Ext F (Fin n → F)} {A : Form F (Fin n → F)}
    (m : OnAxes L x) (u : ∀ i ∈ L, ∀ k ∈ L, A.val (axis F i) (axis F k) = 0) :
    A.C x = x := by
  induction m with
  | unit => exact A.one
  | zero => exact map_zero _
  | add _ _ l r => rw [map_add,l,r]
  | scale _ _ l => rw [map_smul,l]
  | @left y i e v l =>
    rw [basisElt,A.expand,l,v.cut_eq (g := 0) (fun k a => u _ e _ a),
        map_zero,LinearMap.zero_apply,add_zero]

namespace Save
variable (g : Guide E) (b : g.Heads) (v : Alt B)

def held (P : H → FamilyOut F (Fin n)) : FamilyOut F (Fin n) :=
  if E.full (R.ofAxis b.val) then g.born b v P else P (R.ofAxis b.val)

theorem idle (f : ¬E.full (R.ofAxis b.val)) :
    {k | g.boss k = b} = {R.ofAxis b.val} := by
  rw [g.fibers]
  ext k
  exact ⟨fun e => (E.singleton e f).symm,fun e => by
    change k = _ at e; subst k; exact E.eqv.refl _⟩

theorem neutral (m : Shape R p s P) (clean : NoInside R B)
    (f : ¬E.full (R.ofAxis b.val)) (w x) (d : Raw (P (R.ofAxis b.val)) w x) :
    g.contract v x = x := by
  obtain ⟨_,_,z⟩ := d
  have l := m.place _ z
  have y : OnAxes {i | g.toHead i = b} x := by rw [Set.ext (g.single b f)]; exact l
  rw [g.local_contract v _ y,no_contact l (A := matrixForm v) (fun i a j u => by
    rw [matrix_at]; exact clean i j (Eq.trans a (Eq.symm u)))]
  apply y.fixed
  intro i u
  have d : ¬E.full (R.ofAxis i) := by rw [(g.single b f i).mp u]; exact f
  simp [Guide.entry,Guide.coeff,d]

theorem related (m : Shape R p s P) (clean : NoInside R B) :
    Related (grouped P g.boss b) (held g b v P) (g.contract v) := by
  unfold held
  split
  · exact g.born_related b v m ‹_›
  next f =>
    rw [grouped,idle g b f,only_one (m.real _).empty]
    intro w x
    constructor
    · exact fun a => ⟨_,a,neutral g b v m clean f _ _ a⟩
    · rintro ⟨_,u,rfl⟩; rwa [neutral g b v m clean f _ _ u]

end Save

end

/-! Transition to a positive length, to a shorter positive
length, or to the state immediately before a pop. -/
namespace Save
variable (g : Guide E) (b : g.Heads) (v : Alt B)
  (m : Loaded R s p h P) (o : ∀ i, s i % 2 = 1)
  (u : Wedge.Compatible p s (matrixForm v) (matrixForm D.form))
  (d : ∃ z : ℤ × ℤ, ∀ i, D.c i ≠ 0 → (p i,s i) = z)
  (f : E.full (R.ofAxis b.val)) (clean : NoInside R B)

def expires (h : Fin n → Pile F) (t : ℕ) :=
  g.stage.level b.val = 1 ∧ endsAt (h b.val) t

def update (x : Data F) (h : Fin n → Pile F) (t : ℕ) (i : Fin n) :=
  if g.stage.level i = 2 then
    Pile.add (h i) t (Wedge.home R i).val (g.coeff i) x i.val
  else if g.stage.level i = 1 then Pile.resize (h i) ((h i).1-t) else h i

theorem stage_at (i : Fin n) (a : g.toHead i = b) :
    g.stage.level i = g.stage.level b.val := by
  rw [← g.stage.common i,show g.stage.pin i = b.val from congrArg Subtype.val a]

include m in
theorem old (z : ¬E.full (R.ofAxis b.val)) :
    Shelf s p h b.val {i | g.toHead i = b} (P (R.ofAxis b.val)) := by
  have a := m (R.ofAxis b.val)
  rw [g.old_pin b z,← Set.ext (g.single b z)] at a
  exact a

include m o u d clean in
theorem rim (x : Data F) (data : ∀ i k : Fin n, edge x i.val k.val = B i k)
    (pos : 0 < t) (limit : g.stage.level b.val = 1 → 0 < (h b.val).1 → t ≤ (h b.val).1) :
    Rim s (g.advance p t) (update g x h t) b.val {i | g.toHead i = b}
      (held g b v P) (expires g b h t) := by
  rw [held]
  split
  next y =>
    have e := (g.hot _).mpr y
    refine ⟨fun a => (show False from by have := a.1;omega).elim,
      fun _ => push g b v m o u d y clean x data pos ?_⟩
    intro i a
    rw [update,stage_at g b _ a,ite_eq_left e]
  next z =>
    have a := old g b m z
    have l := mt (g.hot _).mp z
    have u := g.stage.max b.val
    by_cases e : g.stage.level b.val = 1
    · rw [expires,and_iff_right e]
      refine a.shorten (limit e) ?_ ?_
      · intro i q
        have y := stage_at g b i q
        have b' : g.stage.pin i = b.val := congrArg Subtype.val (show g.toHead i = b from q)
        rw [Guide.advance,g.speed,y,e,b',stretch]
        by_cases r : b.val = i <;> simp [r]
      · intro i q; simp [update,stage_at g b i q,e]
    · have k : g.stage.level b.val = 0 := by omega
      refine ⟨fun a => (e a.1).elim,fun _ => a.move ?_ ?_⟩
      · intro i q; simp [Guide.advance,g.speed,stage_at g b i q,k]
      · intro i q; simp only [update,stage_at g b i q,ite_eq_right l,ite_eq_right e]
        exact Pile.Same.refl _

end Save

end NR53.Front
