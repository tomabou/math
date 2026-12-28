import WeightedEdmonds.Valuation.Descent

/-!
# The constant-in-noise part grows with the precision

Free coordinates are left unchanged. Specializing the noise to zero
before reducing gives the same coefficient at every precision at
which the test is integral.
-/

noncomputable section
namespace Weighted.Gauss

open MvPolynomial Module Weighted.Hasse Set

variable {K Γ k U I J E : Type} [Field K] [Field k] [Field E]
    [Algebra k E] [LinearOrderedCommGroupWithZero Γ] {u : Valuation K Γ}
    (Y : I → MvPolynomial U K) {s t : K}

theorem finer (h : u t ≤ u s) (f : MvPolynomial I K) :
    norm u (aeval (noisy Y t) f) ≤ norm u (aeval (noisy Y s) f) := by
  rw [norm_le_iff]
  intro d
  apply le_trans _ (coeff_le u (aeval (noisy Y s) f) d)
  rw [noisy_coeff Y t,noisy_coeff Y s,u.map_mul,u.map_mul,u.map_pow,u.map_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le' h _) zero_le'

def dropNoise (u : Valuation K Γ) (I U : Type) : U ⊕ I → MvPolynomial U u.integer :=
  Sum.elim X (fun _ ↦ 0)

theorem sub_drop (u : Valuation K Γ) (s : K) : sub (dropNoise u I U) ∘ noisy Y s = Y := by
  funext i
  rw [Function.comp_apply,noisy,map_add,map_mul,sub_rename _ Sum.inl id (fun _ ↦ rfl),
    rename_id,sub_X]
  simp [dropNoise,inc]

namespace Data

variable (r : Data u k)

theorem drop_constant (y : U → E) (p : MvPolynomial (U ⊕ I) k) :
    constantCoeff (slice (algebraMap k E) y p) =
      aeval y (r.specialize (dropNoise u I U) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [specialize]
  | add _ _ h g => rw [map_add,map_add,h,g,map_add,map_add]
  | mul_X _ i h =>
    rw [map_mul,map_mul,h,map_mul,map_mul]
    cases i <;> simp [specialize,dropNoise]

theorem drop_exists (p : (r.test (noisy Y s)).integer) :
    ∃ q : (r.test Y).integer, p.val = q.val ∧
      r.specialize (dropNoise u I U) (r.residue (noisy Y s) p) = r.residue Y q := by
  let δ := dropNoise u I U
  have h : norm u (aeval (sub δ ∘ noisy Y s) p.val) ≤ 1 := by
    rw [← sub_aeval,AlgHom.comp_apply]
    exact (sub_le δ _).trans p.property
  have he := r.residue_sub (noisy Y s) δ p ⟨_,h⟩ rfl
  have hall : ∃ q : (r.test (sub δ ∘ noisy Y s)).integer, p.val = q.val ∧
      r.specialize δ (r.residue (noisy Y s) p) = r.residue (sub δ ∘ noisy Y s) q :=
    ⟨⟨_,h⟩,rfl,he⟩
  unfold δ at hall
  rwa [sub_drop] at hall

theorem constant_equal (y : U → E) (p : (r.test (noisy Y s)).integer)
    (q : (r.test (noisy Y t)).integer) (he : p.val = q.val) :
    constantCoeff (slice (algebraMap k E) y (r.residue (noisy Y s) p)) =
      constantCoeff (slice (algebraMap k E) y (r.residue (noisy Y t) q)) := by
  obtain ⟨p',hp,hp'⟩ := r.drop_exists Y p
  obtain ⟨q',hq,hq'⟩ := r.drop_exists Y q
  rw [r.drop_constant,r.drop_constant,hp',hq',show p' = q' from Subtype.ext (hp.symm.trans (he.trans hq))]

end Data

namespace Window

variable {Y} {B : ℕ} [Fintype J] [DecidableEq J]
    {b : Basis J K (restrictTotalDegree I K B)} {w : Window u b Y s}
    {V : Type} {Z : I → MvPolynomial V K}

theorem Match.constant_mem (m : w.Match Z) (r : Data u k) (y : V → E)
    (p : (r.test (noisy Z s)).integer) (hp : p.val.totalDegree ≤ B) :
    constantCoeff (slice (algebraMap k E) y (r.residue (noisy Z s) p)) ∈
      ground k (m.polys r y) := by
  obtain ⟨c,hc⟩ := r.slice_expand (algebraMap k E) y w.ne w.win m.forward m.back p
    ((mem_restrictTotalDegree ..).mpr hp)
  rw [hc,map_sum]
  let A := ground k (m.polys r y)
  apply A.sum_mem
  intro i _
  rw [map_mul,constantCoeff_C]
  exact A.mul_mem (A.algebraMap_mem _) (ground_constant k (m.polys r y) i)

theorem Match.ground_mono {w' : Window u b Y t}
    (m : w.Match Z) (m' : w'.Match Z) (r : Data u k) (y : V → E)
    (hle : u t ≤ u s) :
    ground k (m.polys r y) ≤ ground k (m'.polys r y) := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  let p := m.tests r i
  let q : (r.test (noisy Z t)).integer := ⟨p.val,(finer Z hle p.val).trans p.property⟩
  change constantCoeff (slice (algebraMap k E) y (r.residue (noisy Z s) p)) ∈ _
  rw [r.constant_equal Z y p q rfl]
  exact m'.constant_mem r y q ((mem_restrictTotalDegree ..).mp (frame b Y w.col s i).property)

end Window
end Weighted.Gauss

end

/-!
# Pulling back scalar tests along coordinate projections

At one common chart a test on a subtuple is exactly the corresponding
test on the full tuple with variables renamed. This is an identity on
integral lifts as well as on their residues.
-/

noncomputable section
namespace Weighted.Gauss

open MvPolynomial Module

variable {K Γ k U I L E : Type} [Field K] [Field k] [Field E]
    [LinearOrderedCommGroupWithZero Γ] {u : Valuation K Γ}
    (Z : I → MvPolynomial U K) (s : K) (ι : L → I)

theorem project_noisy (p : MvPolynomial L K) :
    aeval (noisy Z s) (rename ι p) =
      rename (Sum.map id ι) (aeval (noisy (Z ∘ ι) s) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add _ _ h g => rw [map_add,map_add,h,g,map_add,map_add]
  | mul_X _ i h =>
    rw [map_mul,map_mul,h,map_mul,map_mul,rename_X,aeval_X,aeval_X,noisy,noisy,
      map_add,map_mul,rename_C,rename_X,rename_rename]
    rfl

theorem project_norm (u : Valuation K Γ) (p : MvPolynomial L K) :
    norm u (aeval (noisy Z s) (rename ι p)) ≤
      norm u (aeval (noisy (Z ∘ ι) s) p) := by
  rw [project_noisy]
  let δ := fun j ↦ (X (Sum.map (id : U → U) ι j) : MvPolynomial (U ⊕ I) u.integer)
  have he : sub δ = rename (Sum.map id ι) := by
    apply algHom_ext
    intro j
    rw [sub_X,rename_X,inc]
    exact map_X _ _
  rw [← he]
  exact sub_le _ _

theorem project_norm_eq (u : Valuation K Γ) (hi : Function.Injective ι) (p : MvPolynomial L K) :
    norm u (aeval (noisy Z s) (rename ι p)) =
      norm u (aeval (noisy (Z ∘ ι) s) p) := by
  apply (project_norm Z s ι u p).antisymm
  rw [norm_le_iff,project_noisy]
  intro a
  rw [← coeff_rename_mapDomain (Sum.map id ι) (Function.injective_id.sumMap hi)]
  exact coeff_le u _ _

theorem project_slice (φ : k →+* E) (y : U → E) (p : MvPolynomial (U ⊕ L) k) :
    slice φ y (rename (Sum.map id ι) p) = rename ι (slice φ y p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add _ _ h g => rw [map_add,map_add,h,g,map_add,map_add]
  | mul_X _ i h =>
    rw [map_mul,map_mul,h,map_mul,map_mul]
    cases i <;> simp

namespace Data

variable (r : Data u k)

def projectTest (p : (r.test (noisy (Z ∘ ι) s)).integer) : (r.test (noisy Z s)).integer :=
  ⟨rename ι p.val,(project_norm Z s ι u p.val).trans p.property⟩

theorem project_residue (p : (r.test (noisy (Z ∘ ι) s)).integer) :
    r.residue (noisy Z s) (r.projectTest Z s ι p) =
      rename (Sum.map id ι) (r.residue (noisy (Z ∘ ι) s) p) := by
  let P := rename (Sum.map id ι) (r.form (noisy (Z ∘ ι) s) p)
  have he : inc u (U ⊕ I) P = aeval (noisy Z s) (rename ι p.val) := by
    rw [inc,project_noisy,← r.form_spec]
    exact map_rename _ _ _
  rw [r.residue_spec _ _ P he]
  exact map_rename _ _ _

theorem project_poly (φ : k →+* E) (y : U → E) (p : (r.test (noisy (Z ∘ ι) s)).integer) :
    slice φ y (r.residue (noisy Z s) (r.projectTest Z s ι p)) =
      rename ι (slice φ y (r.residue (noisy (Z ∘ ι) s) p)) := by
  rw [r.project_residue,project_slice]

end Data
end Weighted.Gauss

end

/-!
# Numerical tests for transfer from a finite candidate list

For each tuple of candidates and each target row, choose an arbitrary
primitive scalar identity. If any of its coefficient tests is a unit
on the reference, take one such test. This yields a finite list of
numerical tests which is valid simultaneously for all comparisons.
-/

noncomputable section

namespace Weighted.Advance

open MvPolynomial Set Weighted.Transfer

variable {K I Γ J L : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (u : Valuation K Γ) (v : Valuation (MvPolynomial I K) Γ)
    (F : L → MvPolynomial I K) (H : J → MvPolynomial I K)

def Guards (W : Valuation (MvPolynomial I K) Γ) : Prop :=
  ∀ j, W (H j) = 1 ∧
    ∀ g : I → L, ∃ Q, Primitive u (F ∘ g) (H j) Q ∧
      ((∃ i, v (coeffTest (F ∘ g) Q i) = 1) →
        ∃ i, W (coeffTest (F ∘ g) Q i) = 1)

variable {u v F H} {k : Type} [Field k] {B : Type} [CommRing B] [Algebra k B]

theorem Guards.transfer {V W : Valuation (MvPolynomial I K) Γ}
    (hw : Guards u v F H W) (rv : Reduction u v k B)
    (hsc : rv.scalar = algebraMap K (MvPolynomial I K))
    (hV : ∀ a, V (C a) = u a) (hW : ∀ p, W p ≤ V p)
    (hF : ∀ i, V (F i) ≤ 1) (g : I → L) (y : I → v.integer)
    (hy : ∀ i, (y i).val = F (g i)) (hi : AlgebraicIndependent k (rv.big ∘ y))
    (j : J) : V (H j) = 1 := by
  obtain ⟨h,hh⟩ := hw j
  obtain ⟨Q,hq,hg⟩ := hh g
  obtain ⟨e,d,hd⟩ := hq.2.2
  have he := rv.eval_unit y hi _ (hq.2.1 e) ⟨d,hd⟩
  rw [hsc, show (fun i ↦ (y i : MvPolynomial I K)) = F ∘ g from funext hy] at he
  obtain ⟨i,hi⟩ := hg ⟨e,he⟩
  apply transfer_test V W hW _ (RingHom.id _) _ hq.1 _ (fun j ↦ hF (g j)) h ⟨i,hi.ge⟩
  intro l d
  change V (C _) ≤ 1
  rw [hV]
  exact hq.2.1 l d

end Weighted.Advance

end

/-!
# Inheritance of nonpivots for true polynomial charts

Two reference charts can be different. Only their realizations on the
common enlargement have to be related by a coordinate projection.
No calculation of the pivots is required by the search algorithm.
-/

noncomputable section
namespace Weighted.Gauss.Window

open MvPolynomial Module Weighted.Hasse Weighted.Pivot

variable {K Γ k U U' V I L J J' E Ω : Type} [Field K] [Field k] [Field E] [Field Ω]
    [Algebra k E] [Algebra E Ω] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {B B' : ℕ} [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J']
    {b : Basis J K (restrictTotalDegree I K B)} {b' : Basis J' K (restrictTotalDegree L K B')}
    {Y : I → MvPolynomial U K} {Y' : L → MvPolynomial U' K}
    {Z : I → MvPolynomial V K} {s : K} {w : Window u b Y s} {w' : Window u b' Y' s}

theorem Match.project (m : w.Match Z) (ι : L → I)
    (m' : w'.Match (Z ∘ ι)) (hle : B' ≤ B) (r : Data u k) (y : V → E)
    {v : I → Ω} (hv : v ∈ m.plane r y Ω) : v ∘ ι ∈ m'.plane r y Ω := by
  rw [m'.plane_iff]
  intro p hp
  have hd : (r.projectTest Z s ι p).val.totalDegree ≤ B :=
    (totalDegree_rename_le ι p.val).trans (hp.trans hle)
  have he := (m.plane_iff r y v).mp hv _ hd
  rw [r.project_poly,aeval_rename,aeval_rename,Pi.zero_comp] at he
  exact he

variable [LinearOrder I] [LinearOrder L] [IsAlgClosed Ω]

theorem nonpivot (m : w.Match Z) {ι : L → I} (hi : StrictMono ι)
    (m' : w'.Match (Z ∘ ι)) (hle : B' ≤ B) (r : Data u k)
    {y : U → E} {y' : U' → E} {z : V → E} {a : I → E} {a' : L → E}
    {x : I → Ω}
    (hy : AlgebraicIndependent k (Sum.elim y a))
    (hy' : AlgebraicIndependent k (Sum.elim y' a'))
    (hz : AlgebraicIndependent k (Sum.elim z a))
    (hx : AlgebraicIndependent E x)
    {j : L} (hj : j ∉ positions (w'.self.plane r y' Ω)) :
    ι j ∉ positions (w.self.plane r y Ω) := by
  have hz' : AlgebraicIndependent k (Sum.elim z (a ∘ ι)) := by
    have he : Sum.elim z (a ∘ ι) = Sum.elim z a ∘ Sum.map id ι := by
      funext i; cases i <;> rfl
    rw [he]
    exact hz.comp _ (Function.injective_id.sumMap hi.injective)
  rw [w.self.stable m r hy hz hx]
  rw [w'.self.stable m' r hy' hz' (hx.comp _ hi.injective)] at hj
  exact fun h ↦ hj (inherit hi (fun _ hv ↦ m.project ι m' hle r z hv) h)

end Weighted.Gauss.Window

end

/-!
# The finite closure of a list under scaled Hasse differentiation

The derivatives are taken on the scalar tests. Their definition is
independent of all residue fields and every comparison chart. A positive
order that does not annihilate the polynomial lowers its degree.
-/

noncomputable section

namespace Weighted.Gauss

open MvPolynomial Set WeightedCube.Jet WeightedCube.Passage

variable {K I : Type} [Field K] {A : Set (MvPolynomial I K)} {s : K}
    {p : MvPolynomial I K} {B : ℕ}

theorem taylor_constant (s : K) (p : MvPolynomial I K) : coeff 0 (taylor s p) = p := by
  change constantCoeff _ = _
  induction p using MvPolynomial.induction_on with
  | C c => simp [taylor]
  | add _ _ h g => rw [map_add,map_add,h,g]
  | mul_X _ i h => rw [map_mul,map_mul,h]; simp [taylor]

inductive Derived (s : K) (A : Set (MvPolynomial I K)) : MvPolynomial I K → Prop
  | basic (p) (hp : p ∈ A) : Derived s A p
  | zero : Derived s A 0
  | step (p) (hp : Derived s A p) (d : I →₀ ℕ) : Derived s A (coeff d (taylor s p))

namespace Derived

theorem degree (h : Derived s A p) (hb : ∀ f ∈ A, (f : MvPolynomial I K).totalDegree ≤ B) :
    p.totalDegree ≤ B := by
  induction h with
  | basic p hp => exact hb p hp
  | zero => simp
  | step p _ d ih => exact (taylor_degree s p d).trans ih

theorem previous (h : Derived s A p) (ha : p ∉ A) (hp : p ≠ 0) :
    ∃ f, Derived s A f ∧ p.totalDegree < f.totalDegree ∧
      ∃ d ∈ (taylor s f).support, coeff d (taylor s f) = p := by
  induction h with
  | basic p h => exact (ha h).elim
  | zero => exact (hp rfl).elim
  | step f hf d ih =>
    by_cases hd : d = 0
    · rw [hd,taylor_constant] at ha hp ⊢
      exact ih ha hp
    have ht := taylor_joint s f d hp
    have he := size_ne_zero hd
    exact ⟨f,hf,by omega,d,mem_support_iff.mpr hp,rfl⟩

theorem finite_band (s : K) (hf : A.Finite)
    (hb : ∀ f ∈ A, (f : MvPolynomial I K).totalDegree ≤ B) (n j : ℕ)
    (hle : B < j+n) : {f | Derived s A f ∧ j ≤ f.totalDegree}.Finite := by
  induction n generalizing j with
  | zero =>
    apply (finite_empty (α := MvPolynomial I K)).subset
    rintro f ⟨h,hj⟩
    have := h.degree hb
    omega
  | succ n ih =>
    let T := {f | Derived s A f ∧ j+1 ≤ f.totalDegree}
    have ht : T.Finite := ih (j+1) (by omega)
    let R (f : MvPolynomial I K) :=
      (fun d ↦ coeff d (taylor s f)) '' (↑(taylor s f).support : Set _)
    have hR : (⋃ f ∈ T, R f).Finite :=
      ht.biUnion fun f _ ↦ (Finset.finite_toSet _).image _
    apply ((hf.insert 0).union hR).subset
    rintro f ⟨h,hj⟩
    by_cases hh : f ∈ insert 0 A
    · exact Or.inl hh
    rw [mem_insert_iff,not_or] at hh
    obtain ⟨g,hg,hl,d,hd,he⟩ := previous h hh.2 hh.1
    exact Or.inr (mem_biUnion ⟨hg,by omega⟩ ⟨d,hd,he⟩)

theorem finite (s : K) (hf : A.Finite)
    (hb : ∀ f ∈ A, (f : MvPolynomial I K).totalDegree ≤ B) :
    {f | Derived s A f}.Finite :=
  (finite_band s hf hb (B+1) 0 (by omega)).subset fun _ h ↦ ⟨h,Nat.zero_le _⟩

variable {Γ U k : Type} [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} (r : Data u k) (Y : I → MvPolynomial U K)

theorem integral (h : Derived s A p)
    (ha : ∀ f ∈ A, r.test (noisy Y s) f ≤ 1) :
    r.test (noisy Y s) p ≤ 1 := by
  induction h with
  | basic p hp => exact ha p hp
  | zero => rw [map_zero]; exact zero_le'
  | step p _ d ih => exact r.derivative_bound Y s ⟨p,ih⟩ d

end Derived
end Weighted.Gauss

end

/-!
# A degree bound for numerical tests

Apply kernel counting to r+1 polynomials in r variables, then normalize
by a coefficient of greatest valuation norm.
-/

noncomputable section

namespace Weighted.Advance

open MvPolynomial Module Weighted.Transfer Weighted.Count Weighted.Chart

variable {K I Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (u : Valuation K Γ) {B : ℕ}

def relationCap (r B : ℕ) := testDegree (r+1) (B+1)

def guardCap (r B : ℕ) := B + B * relationCap r B

theorem split_eval (G : I → MvPolynomial I K) (H : MvPolynomial I K)
    (p : MvPolynomial (Option I) K) :
    ((optionEquivLeft K I p).map (eval₂Hom (algebraMap K (MvPolynomial I K)) G)).eval H =
      aeval (fun j ↦ Option.elim j H G) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add _ _ h g =>
    rw [map_add,Polynomial.map_add,Polynomial.eval_add,h,g,map_add]
  | mul_X _ j h =>
    rw [map_mul,Polynomial.map_mul,Polynomial.eval_mul,h,map_mul]
    cases j <;> simp

variable [Fintype I]

theorem option_count (B : ℕ) :
    let d := relationCap (Fintype.card I) B
    (Fintype.card I + (B+1)*d).choose ((B+1)*d) < (Fintype.card (Option I)+d).choose d := by
  intro d
  have hc := beats_box (r := Fintype.card I+1) (d := B+1) (B := d)
    (Nat.succ_pos _) (Nat.succ_pos _) le_rfl
  rw [Nat.add_sub_cancel] at hc
  rw [Fintype.card_option, ← Nat.choose_symm_add (a := Fintype.card I+1) (b := d)]
  rw [Nat.add_comm d] at hc
  exact lt_of_le_of_lt (by
    rw [← finrank_total ℚ I,← finrank_box ℚ I]
    exact Submodule.finrank_mono (restrictTotalDegree_le_restrictDegree _ _ _)) hc

theorem bounded_identity (G : I → MvPolynomial I K) (H : MvPolynomial I K)
    (hd : ∀ i, (G i).totalDegree ≤ B) (he : H.totalDegree ≤ B) :
    ∃ Q, Primitive u G H Q ∧
      ∀ j, (coeffTest G Q j).totalDegree ≤ guardCap (Fintype.card I) B := by
  let g (o : Option I) := o.elim H G
  have hg (o : Option I) : (g o).totalDegree ≤ B+1 := by
    apply le_trans _ (Nat.le_succ _)
    cases o with
    | none => exact he
    | some i => exact hd i
  obtain ⟨p,hp,hn,heq⟩ := relation_total g hg (option_count (I := I) B)
  let Q := optionEquivLeft K I p
  have hQ : Q ≠ 0 := (map_ne_zero_iff _ (optionEquivLeft K I).injective).mpr hn
  obtain ⟨j,e,ha,hm⟩ := max_coefficient u Q hQ
  let a := coeff e (Q.coeff j)
  have hp' : 0 < u a := u.pos_iff.mpr ha
  refine ⟨Polynomial.C (C a⁻¹)*Q,⟨?_,?_,j,e,?_⟩,?_⟩
  · rw [Polynomial.IsRoot.def,Polynomial.map_mul,Polynomial.eval_mul]
    unfold Q
    rw [split_eval]
    exact mul_eq_zero_of_right _ heq
  · intro i d
    rw [Polynomial.coeff_C_mul,coeff_C_mul,u.map_mul,u.map_inv]
    exact (inv_mul_le_iff₀ hp').mpr (by rw [mul_one];exact hm i d)
  · rw [Polynomial.coeff_C_mul,coeff_C_mul,u.map_mul,u.map_inv]
    exact inv_mul_cancel₀ hp'.ne'
  · intro i
    rw [coeffTest,← aeval_eq_eval₂Hom,Polynomial.coeff_C_mul]
    have hq : (Q.coeff i).totalDegree ≤ relationCap (Fintype.card I) B :=
      (totalDegree_coeff_optionEquivLeft_le K I p i).trans hp
    apply le_trans _ (Nat.le_add_left _ B)
    apply degree_subst G hd
    apply le_trans (totalDegree_mul _ _)
    rw [totalDegree_C,zero_add]
    exact hq

end Weighted.Advance

end

/-!
# Hasse coefficients preserve homogeneity

Each surviving exponent b in the displacement coefficient at a
comes from the original exponent a+b. The argument applies in every
characteristic, including when a binomial coefficient vanishes.
-/

noncomputable section
namespace Weighted.Hasse

open MvPolynomial

variable {E I : Type} [Field E]

private def Detail (p : MvPolynomial I E) : Prop :=
  ∀ a b, coeff b (coeff a (expand p)) ≠ 0 → coeff (a+b) p ≠ 0

private theorem detail_constant (c : E) : Detail (C c : MvPolynomial I E) := by
  classical
  intro a b
  have he : expand (C c : MvPolynomial I E) = C (C c) := by simp [expand]
  rw [he,coeff_C]
  split
  · next h => rw [← h,zero_add]; exact id
  · simp

private theorem detail_mul {p : MvPolynomial I E} (hp : Detail p) (i : I) :
    Detail (p * X i) := by
  classical
  intro a b h
  have he : expand (X i : MvPolynomial I E) = C (X i) + X i := aeval_X _ _
  rw [map_mul,he,mul_add,coeff_add,mul_comm _ (C (X i)),coeff_C_mul,coeff_add] at h
  by_cases hb : coeff b (X i * coeff a (expand p)) = 0
  · rw [hb,zero_add,coeff_mul_X'] at h
    split at h
    · next hi =>
        have hl : Finsupp.single i 1 ≤ a :=
          Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
        have he : a+b = (a-Finsupp.single i 1+b)+Finsupp.single i 1 := by
          rw [add_right_comm,tsub_add_cancel_of_le hl]
        rw [he,coeff_mul_X]
        exact hp _ _ h
    · simp at h
  · rw [mul_comm,coeff_mul_X'] at hb
    split at hb
    · next hi =>
        have hl : Finsupp.single i 1 ≤ b :=
          Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
        have he : a+b = (a+(b-Finsupp.single i 1))+Finsupp.single i 1 := by
          rw [add_assoc,tsub_add_cancel_of_le hl]
        rw [he,coeff_mul_X]
        exact hp _ _ hb
    · contradiction

theorem occurs (p : MvPolynomial I E) {a b : I →₀ ℕ}
    (h : coeff b (coeff a (expand p)) ≠ 0) : coeff (a+b) p ≠ 0 := by
  classical
  rw [p.as_sum,map_sum,coeff_sum,coeff_sum] at h
  obtain ⟨d,hd,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hp : Detail (monomial d (coeff d p)) :=
    MvPolynomial.induction_on_monomial (motive := Detail) detail_constant
      (fun _ i h ↦ detail_mul h i) d (coeff d p)
  have hh := hp a b he
  rw [coeff_monomial] at hh
  split at hh
  · next he => rw [← he]; exact mem_support_iff.mp hd
  · contradiction

theorem homogeneous_derivative {p : MvPolynomial I E} {j : ℕ}
    (hp : p.IsHomogeneous j) (a : I →₀ ℕ) :
    (coeff a (expand p)).IsHomogeneous (j-a.degree) := by
  intro b hb
  have hh := hp (occurs p hb)
  rw [map_add] at hh
  rw [Finsupp.degree_eq_weight_one]
  rw [← hh]
  exact (Nat.add_sub_cancel_left _ _).symm

end Weighted.Hasse

end

/-!
# A retained list of actual tests on a chart

Take the scaled Hasse closure of a finite list of integral tests.
The reductions form homogeneous Hasse rows as soon as the original
generators are homogeneous. The tests can be used unchanged at a
comparison chart where the generators have become integral.
-/

noncomputable section
namespace Weighted.Gauss

open MvPolynomial Set Weighted.Hasse

variable {I U K Γ k E : Type} [Field K] [Field k] [Field E] [Algebra k E]
    [LinearOrderedCommGroupWithZero Γ] {u : Valuation K Γ}

namespace Data

variable (r : Data u k) (Y : I → MvPolynomial U K) (s : K) (y : U → E)

def view (p : MvPolynomial I K) (h : r.test (noisy Y s) p ≤ 1) : MvPolynomial I E :=
  slice (algebraMap k E) y (r.residue (noisy Y s) ⟨p,h⟩)

def visible (p : MvPolynomial I K) : Prop :=
  ∃ h j, (r.view Y s y p h).IsHomogeneous j

theorem visible_derived {A : Set (MvPolynomial I K)}
    (ha : ∀ p ∈ A, r.visible Y s y p)
    {p : MvPolynomial I K} (hp : Derived s A p) : r.visible Y s y p := by
  induction hp with
  | basic p h => exact ha p h
  | zero =>
    have hz : r.test (noisy Y s) 0 ≤ 1 := by rw [map_zero]; exact zero_le'
    refine ⟨hz,0,?_⟩
    change (slice (algebraMap k E) y (r.residue (noisy Y s) 0)).IsHomogeneous 0
    rw [map_zero,map_zero]
    intro e he
    simp at he
  | step p _ d ih =>
    obtain ⟨h,j,hj⟩ := ih
    have he := homogeneous_derivative hj d
    unfold view at he
    rw [r.derivative_slice] at he
    exact ⟨r.derivative_bound Y s ⟨p,h⟩ d,_,he⟩

end Data

/-- A list of homogeneous scalar tests and the original degree bound. -/
structure Kept (r : Data u k) (Y : I → MvPolynomial U K) (s : K) (y : U → E)
    (B : ℕ) where
  base : Set (MvPolynomial I K)
  finite : base.Finite
  degree : ∀ p ∈ base, p.totalDegree ≤ B
  hom : ∀ p ∈ base, r.visible Y s y p

namespace Kept

variable {r : Data u k} {Y : I → MvPolynomial U K} {s : K} {y : U → E} {B : ℕ}
    (A : Kept r Y s y B)

def all : Set (MvPolynomial I K) := {p | Derived s A.base p}

instance : Fintype A.all := (Derived.finite s A.finite A.degree).fintype

theorem member {p} (hp : p ∈ A.base) : p ∈ A.all := Derived.basic _ hp

theorem bounded (i : A.all) : i.val.totalDegree ≤ B :=
  Derived.degree i.property A.degree

def tests (i : A.all) : (r.test (noisy Y s)).integer :=
  ⟨i.val, (r.visible_derived Y s y A.hom i.property).choose⟩

def polys (i : A.all) : MvPolynomial I E :=
  slice (algebraMap k E) y (r.residue (noisy Y s) (A.tests i))

theorem rows : Rows k A.polys where
  graded := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨_,j,hj⟩ := r.visible_derived Y s y A.hom i.property
    exact ⟨j,hj⟩
  deriv := by
    classical
    intro i d
    let j : A.all := ⟨_, Derived.step _ i.property d⟩
    refine ⟨fun l ↦ if j = l then 1 else 0,?_⟩
    rw [polys,r.derivative_slice]
    change A.polys j = _
    simp

theorem has {p : MvPolynomial I K} (hp : p ∈ A.base)
    (hi : r.test (noisy Y s) p ≤ 1) : r.view Y s y p hi ∈ range A.polys :=
  ⟨⟨_,A.member hp⟩,rfl⟩

theorem test_at {V : Type} (Z : I → MvPolynomial V K)
    (hh : ∀ f ∈ A.base, r.test (noisy Z s) f ≤ 1) (i : A.all) :
    r.test (noisy Z s) i.val ≤ 1 :=
  Derived.integral r Z i.property hh

end Kept
end Weighted.Gauss

end

/-!
# Propagation on a window

All normalized rows of slope zero remain integral by left dominance.
A retained family containing these rows spans the coefficient field.
If the retained translation space has no new pivot, finitely many
numerical tests transfer every row of the window to the comparison.
-/

noncomputable section

namespace Weighted.Gauss.Window

open MvPolynomial Set Module Weighted.Hasse Weighted.Pivot Weighted.Advance

variable {K Γ k U V I J E Ω : Type} [Field K] [Field k] [Field E] [Field Ω]
    [Algebra k E] [Algebra E Ω] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {B : ℕ} [Fintype J] [DecidableEq J]
    {b : Basis J K (restrictTotalDegree I K B)}
    {Y : I → MvPolynomial U K} {Z : I → MvPolynomial V K} {s : K}
    (w : Window u b Y s) (r : Data u k)

def goal (j : J) := (frame b Y w.col s j).val

def first := w.goal '' {j | amount flag (w.col j) = 0}

theorem first_finite : w.first.Finite := (toFinite _).image _

theorem first_degree (f) (hf : f ∈ w.first) : f.totalDegree ≤ B := by
  obtain ⟨i,_,rfl⟩ := hf
  exact (mem_restrictTotalDegree ..).mp (frame b Y w.col s i).property

theorem first_visible (y : U → E) (f) (hf : f ∈ w.first) : r.visible Y s y f := by
  obtain ⟨i,_,rfl⟩ := hf
  exact ⟨(w.self.tests r i).property,_,w.self.pure r y i⟩

theorem first_bound (h : Prefer u (restrictTotalDegree I K B) Y Z w.left)
    (f) (hf : f ∈ w.first) : r.test (noisy Z s) f ≤ 1 := by
  obtain ⟨i,hi,rfl⟩ := hf
  change amount flag (w.col i) = 0 at hi
  have hw := (prefer_fixed b Y w.col Z w.left_ne w.winLeft).mp h i
  apply (row_scale_iff b Y w.col Z w.ne (w.win.base w.ne) i).mpr
  rw [hi,pow_zero] at hw ⊢
  exact (finer Z w.gt.le _).trans hw

def initial (y : U → E) : Kept r Y s y B :=
  ⟨w.first, w.first_finite, w.first_degree, w.first_visible r y⟩

variable {r} {y : U → E} (A : Kept r Y s y B)

theorem retains (hc : w.first ⊆ A.base) : Retained k (w.self.polys r y) A.polys where
  span i := r.slice_expand _ _ w.ne w.win w.self.forward w.self.back (A.tests i)
    ((mem_restrictTotalDegree ..).mpr (A.bounded i))
  constants := by
    intro i hi
    have hz : amount flag (w.col i) = 0 := by
      by_contra hn
      exact hi ((w.self.pure r y i).coeff_eq_zero (by rw [map_zero]; exact Ne.symm hn))
    exact A.has (hc ⟨i,hz,rfl⟩) (w.self.tests r i).property

variable [Fintype I]

variable [LinearOrder I] [Finite U] [IsAlgClosed Ω] [Algebra k Ω] [IsScalarTower k E Ω]

theorem propagate {d : ℕ} {x : I → Ω}
    (hy : AlgebraicIndependent k y) (hx : AlgebraicIndependent E x)
    (hr : 1 ≤ Fintype.card I) (hd : 1 ≤ d)
    (hb : Weighted.Chart.testDegree (Fintype.card I) d ≤ B)
    (hY : ∀ j i, degreeOf j (Y i) ≤ d)
    (hc : w.first ⊆ A.base)
    (hpos : positions (space Ω A.rows.closed A.rows.graded) ⊆ positions (w.self.plane r y Ω))
    (hi : ∀ p ∈ A.base, r.test (noisy Z s) p ≤ 1)
    (W : Valuation (MvPolynomial I K) Γ)
    (hW : ∀ p, W p ≤ r.test (noisy Z s) p)
    (hg : Guards u (r.test (noisy Y s)) (fun i : A.all ↦ i.val) w.goal W) :
    Prefer u (restrictTotalDegree I K B) Y Z s := by
  have ht := r.row_observed hy hx w.ne w.win w.self.forward w.self.back hr hd hb hY
  obtain ⟨g,hg'⟩ := (w.retains A hc).select (w.self.rows r y) A.rows hx ht hpos
  have hi' : AlgebraicIndependent k (r.residue (noisy Y s) ∘ (A.tests ∘ g)) := by
    apply AlgebraicIndependent.of_comp (aeval (joint y x))
    have he : (aeval (joint y x) : MvPolynomial (U ⊕ I) k →ₐ[k] Ω) ∘
        (r.residue (noisy Y s) ∘ (A.tests ∘ g)) =
        (aeval x : MvPolynomial I E →ₐ[E] Ω) ∘ A.polys ∘ g :=
      funext fun i ↦ (joint_eval y x (r.residue _ (A.tests (g i)))).symm
    rw [he]
    exact hg'
  apply (prefer_iff b Y w.col Z w.ne w.win).mpr
  intro j
  exact (hg.transfer (r.comparison _) rfl (r.test_C _) hW (A.test_at Z hi)
    g (A.tests ∘ g) (fun _ ↦ rfl) hi' j).le

end Weighted.Gauss.Window

end

/-!
# Fixed length and bounded degrees for numerical guards

One relation per tuple and target is enough. In case of a vanished
coefficient test the corresponding slot can simply repeat the target.
No independence computation is used.
-/

noncomputable section

namespace Weighted.Advance

open MvPolynomial Set

variable {K I Γ J L : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (u : Valuation K Γ) (v : Valuation (MvPolynomial I K) Γ)
    (F : L → MvPolynomial I K) (H : J → MvPolynomial I K)

abbrev Label (I J L : Type) := J ⊕ (J × (I → L))

variable [Fintype I] {B : ℕ}

theorem bounded_guards (hv : ∀ j, v (H j) = 1)
    (hf : ∀ i, (F i).totalDegree ≤ B) (hh : ∀ j, (H j).totalDegree ≤ B) :
    ∃ S : Label I J L → MvPolynomial I K,
      (∀ i, v (S i) = 1) ∧
      (∀ i, (S i).totalDegree ≤ guardCap (Fintype.card I) B) ∧
      ∀ W : Valuation (MvPolynomial I K) Γ, (∀ i, W (S i) = 1) → Guards u v F H W := by
  classical
  have hm (j : J) : (H j).totalDegree ≤ guardCap (Fintype.card I) B :=
    (hh j).trans (Nat.le_add_right ..)
  choose Q hQ hd using fun j (g : I → L) ↦
    bounded_identity u (F ∘ g) (H j) (fun i ↦ hf (g i)) (hh j)
  let test (p : J × (I → L)) (i : ℕ) :=
    coeffTest (F ∘ p.2) (Q p.1 p.2) i
  have aux (p : J × (I → L)) :
      ∃ a : MvPolynomial I K, v a = 1 ∧ a.totalDegree ≤ guardCap (Fintype.card I) B ∧
        ((∃ i, v (test p i) = 1) → ∃ i, a = test p i) := by
    by_cases h : ∃ i, v (test p i) = 1
    · obtain ⟨i,hi⟩ := h
      exact ⟨_,hi,hd p.1 p.2 i,fun _ ↦ ⟨i,rfl⟩⟩
    · exact ⟨_,hv p.1,hm _,fun hz ↦ (h hz).elim⟩
  choose f ha hb hg using aux
  refine ⟨Sum.elim H f, ?_, ?_, ?_⟩
  · exact Sum.rec hv ha
  · exact Sum.rec hm hb
  · intro W hw j
    refine ⟨hw (.inl j),?_⟩
    intro g
    refine ⟨_,hQ j g,?_⟩
    intro h
    obtain ⟨i,hi⟩ := hg (j,g) h
    have he : W (f (j,g)) = 1 := hw (.inr (j,g))
    rw [hi] at he
    exact ⟨i,he⟩

theorem length [Fintype J] [Fintype L] [DecidableEq I] :
    Fintype.card (Label I J L) =
      Fintype.card J + Fintype.card J * (Fintype.card L)^Fintype.card I := by
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fun]

end Weighted.Advance

namespace Weighted.Gauss.Window

end Weighted.Gauss.Window

end
