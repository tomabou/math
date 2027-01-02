import NR53.CrossEffect

/-! Agreement of the proportionality constants across each edge.
Using the exact update avoids differentiation of rational functions. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs
section
open Matrix Filter
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {t u : U → F} {i j l : U} {a b c : F}
  (R : Hubs D H) [Infinite F] (g : D.Generic t)

include g
omit [Infinite F] in
theorem reverse_ne (p : D.pair (D.formAt t) (D.row t) i l ≠ 0) :
    D.pair (D.formAt t) (D.row t) l i ≠ 0 := by
  rw [reverse g l i]; exact neg_ne_zero.mpr p

theorem through (edge : D.pair (D.formAt t) (D.row t) i l ≠ 0)
    (left : D.pair (D.formAt t) (D.row t) i j = 0)
    (right : D.pair (D.formAt t) (D.row t) l j = 0) :
    R.ratio t j (R.tag i) = R.ratio t j (R.tag l) := by
  have pi := R.on_direction left (R.full_of_edge g edge)
  have pl := R.on_direction right (R.full_of_edge g (reverse_ne g edge))
  obtain ⟨c,hc⟩ := R.multiple g (i := j) (j := l) (by rw [reverse g,right,neg_zero])
  have st := (Poly.affine 1 c).nz (t := 0) (by simp)
  obtain ⟨a,⟨u,h⟩,ha,ok⟩ := ((g.change l).and ((eventually_cofinite_ne (0:F)).and st)).exists
  have p := not_ne_iff.mp (mt (h.edge i j).mp (not_not.mpr left))
  change (D.J i *ᵥ D.row u) ⬝ᵥ D.change u j = 0 at p
  rw [h.row,h.scale pl hc,dotProduct_smul,smul_eq_mul] at p
  replace p := (mul_eq_zero.mp p).resolve_left ok

  have cross : (D.J i *ᵥ D.change t l) ⬝ᵥ D.change t j =
      -(R.ratio t j (R.tag i) * (D.dirAt t i ⬝ᵥ D.change t l)) := by
    rw [dotProduct_comm, (D.dir i).alt.skew,pi,dotProduct_smul,
      smul_eq_mul,dotProduct_comm]
  have self : (D.J i *ᵥ D.change t l) ⬝ᵥ D.change t l = 0 :=
    by rw [dotProduct_comm,(D.dir i).alt _]
  change (D.J i *ᵥ D.row t) ⬝ᵥ D.change t j = 0 at left
  rw [mulVec_add,mulVec_smul,add_dotProduct,smul_dotProduct,dotProduct_add,
    dotProduct_add,dotProduct_smul,dotProduct_smul,cross,self,left] at p
  change D.dirAt t i ⬝ᵥ D.change t l ≠ 0 at edge
  have z : (R.ratio t j (R.tag l) - R.ratio t j (R.tag i)) *
      (D.dirAt t i ⬝ᵥ D.change t l) * a = 0 := by
    convert p using 1
    simp only [smul_eq_mul,Family.dirAt]
    ring
  exact (sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_right ha)).resolve_right edge)).symm

omit g
inductive Linked (R : Hubs D H) (t : U → F) : H → H → Prop
  | refl (k : H) : Linked R t k k
  | edge (i j : U) (h : D.pair (D.formAt t) (D.row t) i j ≠ 0) :
      Linked R t (R.tag i) (R.tag j)
  | symm {k l} : Linked R t k l → Linked R t l k
  | trans {k l n} : Linked R t k l → Linked R t l n → Linked R t k n

variable {R} {k n : H}

theorem Linked.full (e : R.Linked t k n) (h : D.Generic t) :
    R.Full t k ↔ R.Full t n := by
  induction e with
  | refl => rfl
  | edge i j h' => exact iff_of_true (R.full_of_edge h h') (R.full_of_edge h (reverse_ne h h'))
  | symm _ ih => exact ih.symm
  | trans _ _ a b => exact a.trans b

theorem Linked.scale (e : R.Linked t k n) (h : D.Generic t)
    (far : ¬ R.Linked t k (R.tag j)) :
    R.ratio t j k = R.ratio t j n := by
  induction e with
  | refl => rfl
  | edge i l p =>
    exact through R h p (by by_contra u; exact far (.edge _ _ u))
      (by by_contra u; exact far ((Linked.edge i l p).trans (.edge _ _ u)))
  | symm q ih => exact (ih (fun u => far (q.symm.trans u))).symm
  | trans q _ a b => exact (a far).trans (b (fun u => far (q.trans u)))

end

/-! P.4.7--P.4.8. On a full component, every variation from outside
is a multiple of the same functional, including mixed variations. -/
section
open Matrix Filter Finset
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {t u : U → F}
  {k m : H} {i j : U} {a : F} {z : I → F}

def Here (R : Hubs D H) (t : U → F) (k : H) (z : I → F) :=
  ∀ x, ¬R.Linked t k (R.ofAxis x) → z x = 0

def Away (R : Hubs D H) (t : U → F) (k : H) (z : I → F) :=
  ∀ x, R.Linked t k (R.ofAxis x) → z x = 0

theorem linked_map (e : R.Linked t k m)
    (q : ∀ i j, D.pair (D.formAt t) (D.row t) i j ≠ 0 →
      D.pair (D.formAt u) (D.row u) i j ≠ 0) : R.Linked u k m := by
  induction e with
  | refl => exact .refl _
  | edge i j p => exact .edge _ _ (q i j p)
  | symm _ a => exact a.symm
  | trans _ _ a b => exact a.trans b

theorem linked_iff (g : D.Change t i a u) :
    R.Linked u k m ↔ R.Linked t k m := by
  exact ⟨fun e => linked_map e (fun j k => (g.edge j k).mp),
    fun e => linked_map e (fun j k => (g.edge j k).mpr)⟩

variable [Infinite F]

theorem proportional (g : D.Generic t) (f : R.Full t k) (far : ¬ R.Linked t k (R.tag j))
    (x : I) (e : R.Linked t k (R.ofAxis x)) :
    D.change t j x = R.ratio t j k * D.row t x := by
  rw [e.scale g far]
  have b := (e.full g).mp f
  rcases R.cover x with h|⟨i,rfl⟩
  · unfold ratio
    conv_rhs => arg 2; rw [h]
    rw [div_mul_cancel₀ _ b]
    exact congrArg _ h
  · exact R.on_tip (by by_contra p; exact far (e.trans (.edge i j p))) b

theorem foreign (g : D.Generic t) (f : R.Full t k) (far : ¬ R.Linked t k (R.tag j))
    (p : R.Here t k z) (a : z ⬝ᵥ D.row t = 0) : z ⬝ᵥ D.change t j = 0 := by
  calc
    _ = z ⬝ᵥ (R.ratio t j k • D.row t) := by
      apply sum_congr rfl
      intro x _
      by_cases h : R.Linked t k (R.ofAxis x)
      · exact congrArg (z x * ·) (proportional g f far x h)
      · simp [p x h]
    _ = 0 := by rw [dotProduct_smul,a,smul_zero]

theorem foreign_mixed (g : D.Generic t) (f : R.Full t k)
    (left : ¬R.Linked t k (R.tag i)) (right : ¬R.Linked t k (R.tag j))
    (p : R.Here t k z) (q : z ⬝ᵥ D.row t = 0) :
    z ⬝ᵥ D.formAt t *ᵥ D.mixed t i j = 0 := by
  apply ev_quadratic (a := z ⬝ᵥ D.change t j)
    (c := z ⬝ᵥ (D.formAt t*D.J i*D.formAt t) *ᵥ (D.J j *ᵥ D.change t i))
  refine (g.change i).mono ?_
  rintro a ⟨v,r⟩
  have e : z ⬝ᵥ D.row v = 0 := by
    rw [r.row,dotProduct_add,dotProduct_smul,q,foreign g f left p q,smul_zero,add_zero]
  have c : z ⬝ᵥ D.formAt v *ᵥ D.dirAt v j = 0 :=
    foreign r.regular (R := R) (k := k) (j := j) ((r.nz _).mpr f)
      (fun h => right ((linked_iff r).mp h))
      (fun x h => p x (fun s => h ((linked_iff r).mpr s))) e
  rw [r.tangent j _ _ r.form] at c
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul] at c
  exact c

end

end NR53.Skew.Hubs
