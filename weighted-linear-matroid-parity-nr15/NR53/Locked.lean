import NR53.Components

/-! Coordinate projections for the connected parts of P.4. These
are used in the proof, not supplied as precomputed data. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs
section
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} (R : Hubs D H) (t : U → F) (k : H)

def cut (x : I → F) (i : I) : F :=
  if R.Linked t k (R.ofAxis i) then x i else 0

theorem self (i : I) : R.Linked t (R.ofAxis i) (R.ofAxis i) := .refl _

theorem home : R.Linked t k (R.ofAxis (R.hub k)) := by rw [R.own]; exact .refl _

theorem localize (x : I → F) : R.Here t k (R.cut t k x) :=
  fun _ h => ite_eq_right h

theorem remote (x : I → F) : R.Away t k (x - R.cut t k x) :=
  fun i h => by rw [Pi.sub_apply,cut,ite_eq_left h,sub_self]

theorem cut_add (x y : I → F) :
    R.cut t k (x+y) = R.cut t k x + R.cut t k y := by
  ext i; simp only [cut,Pi.add_apply]; split <;> simp

theorem cut_smul (x : I → F) (b : F) :
    R.cut t k (b • x) = b • R.cut t k x := by
  ext i; simp only [cut,Pi.smul_apply]; split <;> simp

theorem cut_dot (x y : I → F) :
    R.cut t k x ⬝ᵥ y = x ⬝ᵥ R.cut t k y := by
  apply sum_congr rfl
  intro i _
  simp only [cut]; split <;> simp

theorem cut_ext {x y : I → F} (e : ∀ k, R.cut t k x = R.cut t k y) : x = y := by
  ext i
  simpa only [cut,ite_eq_left (R.self t i)] using congrFun (e (R.ofAxis i)) i

variable {R t k} {l : H} {x y : I → F} {i : U}

theorem Linked.cut (e : R.Linked t k l) (x : I → F) :
    R.cut t k x = R.cut t l x := by
  ext i
  have h : R.Linked t k (R.ofAxis i) ↔ R.Linked t l (R.ofAxis i) :=
    ⟨e.symm.trans,e.trans⟩
  simp only [Hubs.cut,h]

theorem Here.eq (h : R.Here t k x) : R.cut t k x = x := by
  ext i
  rw [cut]
  split <;> [rfl; exact (h i (by assumption)).symm]

theorem Away.eq (h : R.Away t k x) : R.cut t k x = 0 := by
  ext i; simp only [cut,Pi.zero_apply]; split <;> [exact h _ (by assumption); rfl]

theorem Here.elsewhere (h : R.Here t k x) (e : ¬R.Linked t k l) :
    R.Away t l x := fun _ q => h _ (fun s => e (s.trans q.symm))

theorem here_dir (R : Hubs D H) (t : U → F) (i : U) (z : I → F) :
    R.Here t (R.tag i) (D.J i *ᵥ z) := by
  intro l h
  exact R.on_tag (fun q => h (q.symm ▸ R.self t l)) z

end

/-! Local characterization of the generated space. At full components
there is exactly one linear condition. Otherwise only a pivot,
or no coordinate at all, can occur. -/
section
open Matrix Finset

section
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {t : U → F} {k l : H}
  {x z : I → F} {i j : U}

def Line (R : Hubs D H) (t : U → F) (k : H) (x : I → F) :=
  (∃ a : F, x = a • axis F (R.hub k)) ∧ (R.Silent t k → x = 0)

def Space (R : Hubs D H) (t : U → F) (x : I → F) :=
  (∀ k, R.Full t k → R.cut t k x ⬝ᵥ D.row t = 0) ∧
    (∀ k, ¬R.Full t k → R.Line t k (R.cut t k x))

def coeff (R : Hubs D H) (t : U → F) (z : I → F) (k : H) :=
  z (R.hub k) / D.row t (R.hub k)

theorem cut_all (h : ∀ k, R.cut t k x ⬝ᵥ z = 0) : x ⬝ᵥ z = 0 := by
  classical
  let f : I → Set I := fun i => {j | R.Linked t (R.ofAxis i) (R.ofAxis j)}
  have eq (i j : I) : f j = f i ↔ R.Linked t (R.ofAxis i) (R.ofAxis j) := by
    refine ⟨fun e => show j ∈ f i from e ▸ (show j ∈ f j from .refl _),fun e => ?_⟩
    ext l
    exact ⟨e.trans,e.symm.trans⟩
  rw [dotProduct,← sum_fiberwise univ f]
  apply sum_eq_zero
  intro s _
  by_cases q : ∃ i, f i = s
  · obtain ⟨i,rfl⟩ := q
    rw [sum_filter]
    refine Eq.trans ?_ (h (R.ofAxis i))
    apply sum_congr rfl
    intro j _
    simp [cut,eq]
  · have n (i : I) : f i ≠ s := fun e => q ⟨i,e⟩
    simp [n]

theorem dot_coeff {x₀ : I} (p : ∀ i, z ⬝ᵥ D.dirAt t i = 0) (b : R.Full t k) (a : R.ofAxis x₀ = k) :
    z x₀ = R.coeff t z k * D.row t x₀ := by
  obtain ⟨d,q⟩ := b.proportion z
    (fun i _ => (dotProduct_comm _ _).trans (p i))
  have h := q (R.hub k) (R.own k)
  rw [coeff,h,mul_div_cancel_right₀ _ b]
  exact q _ a

variable [Infinite F] (g : D.Generic t)

include g in
theorem dot_link (p : ∀ i, z ⬝ᵥ D.dirAt t i = 0) (q : ∀ i j, z ⬝ᵥ D.mixed t i j = 0)
    (e : R.Linked t k l) : R.coeff t z k = R.coeff t z l := by
  induction e with
  | refl => rfl
  | symm _ h => exact h.symm
  | trans _ _ h k => exact h.trans k
  | edge i j h =>
    have c (b : U) (f : R.Full t (R.tag b)) (v : I → F) :
        z ⬝ᵥ D.J b *ᵥ v = -(R.coeff t z (R.tag b) * (D.dirAt t b ⬝ᵥ v)) := by
      rw [R.act,dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
        dot_axis,dot_axis,dot_coeff p f rfl,dot_coeff p f (R.own _),Family.dirAt,R.dot]
      ring
    have u := q i j
    rw [Family.mixed,dotProduct_add,c i (R.full_of_edge g h),c j (R.full_of_edge g (reverse_ne g h))] at u
    have d : D.dirAt t j ⬝ᵥ D.change t i = -(D.dirAt t i ⬝ᵥ D.change t j) :=
      reverse g _ _
    rw [d] at u
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (R.coeff t z (R.tag i) - R.coeff t z (R.tag j)) *
      (D.dirAt t i ⬝ᵥ D.change t j) = 0 by
        rw [sub_mul]
        rw [mul_neg,neg_neg] at u
        exact sub_eq_zero.mpr (eq_of_neg_add_eq_zero u))).resolve_right
    exact h

end

/-! The converse implication from the separate linear conditions
to membership in the generated space. -/
section
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {t : U → F} {k : H} {x z : I → F}

theorem line_test (p : ∀ i, z ⬝ᵥ D.dirAt t i = 0)
    (b : ¬ R.Full t k) (a : R.Line t k x) : x ⬝ᵥ z = 0 := by
  by_cases s : R.Silent t k
  · rw [a.2 s,zero_dotProduct]
  have e : D.row t (R.hub k) = 0 := not_ne_iff.mp b
  unfold Silent at s
  simp only [not_forall,exists_prop] at s
  obtain ⟨l,h,u⟩ := s
  rcases R.cover l with eq|⟨i,rfl⟩
  · rw [h] at eq; exact (u (eq ▸ e)).elim
  · change R.tag i = k at h
    have q := (dotProduct_comm _ _).trans (p i)
    rw [Family.dirAt,R.dot,h,e,zero_mul,zero_sub,neg_eq_zero] at q
    obtain ⟨v,rfl⟩ := a.1
    rw [smul_dotProduct,axis_dot,(mul_eq_zero.mp q).resolve_left u,smul_zero]

variable [Infinite F]

theorem full_test (g : D.Generic t) (p : ∀ i, z ⬝ᵥ D.dirAt t i = 0)
    (q : ∀ i j, z ⬝ᵥ D.mixed t i j = 0) (b : R.Full t k)
    (loc : R.Here t k x) (o : x ⬝ᵥ D.row t = 0) : x ⬝ᵥ z = 0 := by
  calc
    _ = x ⬝ᵥ R.coeff t z k • D.row t := by
      apply sum_congr rfl
      intro j _
      by_cases e : R.Linked t k (R.ofAxis j)
      · rw [dot_link g p q e]
        exact congrArg (x j * ·) (dot_coeff p ((e.full g).mp b) rfl)
      · simp [loc _ e]
    _ = 0 := by rw [dotProduct_smul,o,smul_zero]

theorem Space.enough (a : R.Space t x) (g : D.Generic t) : D.Generates t x := by
  intro z p q
  rw [dotProduct_comm]
  apply cut_all (R := R) (t := t)
  intro k
  by_cases b : R.Full t k
  · exact full_test g p q b (R.localize t k _) (a.1 k b)
  · exact line_test p b (a.2 k b)

end

end

/-! Testing the generators against a restricted input functional. -/
section
open Matrix Finset Classical

section
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {t : U → F} {k l : H} {x z : I → F} {i j : U}

theorem cut_act (R : Hubs D H) (t : U → F) (k : H) (i : U) (z : I → F) :
    R.cut t k (D.J i *ᵥ z) = if R.Linked t k (R.tag i) then D.J i *ᵥ z else 0 := by
  split
  next h => rw [h.cut,(R.here_dir _ _ _).eq]
  next h => exact ((R.here_dir _ _ _).elsewhere (fun p => h p.symm)).eq

theorem dot_dir (R : Hubs D H) (t : U → F) (k : H) (i : U) :
    R.cut t k (D.row t) ⬝ᵥ D.dirAt t i = 0 := by
  rw [cut_dot,Family.dirAt,cut_act]
  split <;> [exact (D.dir i).alt _; rw [dotProduct_zero]]

theorem dot_change (R : Hubs D H) (t : U → F) (k : H) (i j : U) :
    R.cut t k (D.row t) ⬝ᵥ (D.J i *ᵥ D.change t j) =
      if R.Linked t k (R.tag i) then -D.pair (D.formAt t) (D.row t) i j else 0 := by
  rw [cut_dot,cut_act]
  split
  · rw [(D.dir i).alt.skew,dotProduct_comm]; rfl
  · rw [dotProduct_zero]

theorem dot_mixed (R : Hubs D H) (g : D.Generic t) (k : H) (i j : U) :
    R.cut t k (D.row t) ⬝ᵥ D.mixed t i j = 0 := by
  rw [Family.mixed,dotProduct_add,dot_change,dot_change,reverse g j i,neg_neg]
  by_cases q : D.pair (D.formAt t) (D.row t) i j = 0
  · simp [q]
  · have e := Linked.edge (R := R) i j q
    have u : R.Linked t k (R.tag i) ↔ R.Linked t k (R.tag j) :=
      ⟨fun l => l.trans e,fun l => l.trans e.symm⟩
    simp only [u]; split <;> simp

theorem dot_row (R : Hubs D H) (g : D.Generic t) (p : D.Generates t x) (k : H) :
    R.cut t k x ⬝ᵥ D.row t = 0 := by
  rw [cut_dot,dotProduct_comm]
  exact p _ (R.dot_dir t k) (R.dot_mixed g k)

variable [Infinite F] (g : D.Generic t)
include g

theorem Linked.locked (e : R.Linked t k l) (b : ¬R.Full t k) : k = l := by
  induction e with
  | refl => rfl
  | edge i j p => exact (b (R.full_of_edge g p)).elim
  | symm q h => exact (h (mt (q.full g).mp b)).symm
  | trans q _ a c => exact (a b).trans (c (mt (q.full g).mpr b))

theorem fixed (R : Hubs D H) (p : D.Generates t x) (j : I)
    (h : D.row t (R.hub (R.ofAxis j)) = 0)
    (z : j = R.hub (R.ofAxis j) → R.Silent t (R.ofAxis j)) : x j = 0 := by
  have q (i : U) (v : I → F) (f : ∀ k, D.row t k = 0 → v k = 0) : (D.J i *ᵥ v) j = 0 := by
    by_cases e : R.ofAxis j = R.tag i
    · rw [R.act,← e,f _ h,zero_smul]
      by_cases y : j = R.hub (R.ofAxis j)
      · rw [f _ (z y _ e.symm),zero_smul,sub_zero]; rfl
      · simp [axis,y]
    · exact R.on_tag e _
  rw [← axis_dot x j]
  refine p _ (fun i => ?_) (fun i l => ?_)
  · rw [axis_dot]; exact q _ _ (fun _ h => h)
  · rw [axis_dot,Family.mixed,Pi.add_apply,q i _ (fun _ h => g.zero h _),
      q l _ (fun _ h => g.zero h _),add_zero]

theorem necessary (R : Hubs D H) (p : D.Generates t x) : R.Space t x := by
  refine ⟨fun k _ => R.dot_row g p k,fun k b => ?_⟩
  have r (j) (h : R.Linked t k (R.ofAxis j)) :
      D.row t (R.hub (R.ofAxis j)) = 0 := not_ne_iff.mp (mt (h.full g).mpr b)
  have a : R.cut t k x = x (R.hub k) • axis F (R.hub k) := by
    ext j
    by_cases e : j = R.hub k
    · subst j; simp [cut,R.home,axis]
    have n : (x (R.hub k) • axis F (R.hub k)) j = 0 := by simp [axis,e]
    rw [n,cut]
    split
    next h =>
      exact fixed g R p _ (r _ h) (fun z => (e (by rw [z,← h.locked g b])).elim)
    · rfl
  refine ⟨⟨_,a⟩,fun s => ?_⟩
  have m := fixed g R p _ (r _ (R.home t k))
    (fun _ => by rw [R.own]; exact s)
  rw [a,m,zero_smul]

end

/-! P.4.8. The interaction of different components vanishes on the
generated subspace. An outside vector need not be given by a list
of outside generators. -/
section
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {t : U → F} {k l : H}
  {x z : I → F} {i j : U}
variable [Infinite F] (g : D.Generic t) (b : R.Full t k)
  (p : R.Here t k z) (q : z ⬝ᵥ D.row t = 0)

include g b p q
theorem remote_dir (i : U) :
    z ⬝ᵥ D.formAt t *ᵥ (D.dirAt t i - R.cut t k (D.dirAt t i)) = 0 := by
  unfold Family.dirAt
  rw [cut_act]
  split
  · rw [sub_self,mulVec_zero,dotProduct_zero]
  next h => rw [sub_zero]; exact foreign g b h p q

theorem remote_cross (hi : ¬R.Linked t k (R.tag i)) (hj : R.Linked t k (R.tag j)) :
    z ⬝ᵥ D.formAt t *ᵥ (D.J i *ᵥ D.change t j) = 0 := by
  have n : D.pair (D.formAt t) (D.row t) i j = 0 := by
    by_contra e; exact hi (hj.trans (Linked.edge i j e).symm)
  obtain ⟨a,h⟩ := R.multiple g n
  rw [h,mulVec_smul,dotProduct_smul]
  have v : z ⬝ᵥ D.formAt t *ᵥ D.dirAt t i = 0 := foreign g b hi p q
  rw [v,smul_zero]

theorem remote_mix (i j : U) :
    z ⬝ᵥ D.formAt t *ᵥ (D.mixed t i j - R.cut t k (D.mixed t i j)) = 0 := by
  rw [Family.mixed,cut_add,cut_act,cut_act]
  split
  next a =>
    split
    · rw [sub_self,mulVec_zero,dotProduct_zero]
    next d =>
      rw [add_zero,add_sub_cancel_left]
      exact remote_cross g b p q d a
  next a =>
    split
    next d =>
      rw [zero_add,add_sub_cancel_right]
      exact remote_cross g b p q a d
    next d =>
      rw [zero_add,sub_zero]
      exact foreign_mixed g b a d p q

theorem remote_all (u : D.Generates t x) :
    z ⬝ᵥ D.formAt t *ᵥ (x - R.cut t k x) = 0 := by
  let v := z ᵥ* D.formAt t
  have e (x) : z ⬝ᵥ D.formAt t *ᵥ (x - R.cut t k x) =
      (v - R.cut t k v) ⬝ᵥ x := by
    rw [dotProduct_mulVec,sub_dotProduct,dotProduct_sub,cut_dot]
  rw [e]
  exact u _ (fun i => (e _).symm.trans (remote_dir g b p q i))
    (fun i j => (e _).symm.trans (remote_mix g b p q i j))

omit g b p q

end

end

/-! Restrict the feedback to a connected component, without changing
the ambient dimension. The operator is the identity on outside rows. -/
section
open Matrix Classical Finset
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} (R : Hubs D H) (t : U → F) (k : H)

def group := univ.filter (fun i => R.Linked t k (R.tag i))
def inside := D.part t (R.group t k)
def outside := D.part t (R.group t k)ᶜ
def inner := 1 + R.inside t k * D.formAt t
def normal := y D.B (R.outside t k) D.c

theorem divide : R.inside t k + R.outside t k = D.L t :=
  sum_add_sum_compl _ _

theorem inside_eq (v : I → F) :
    R.inside t k *ᵥ v = R.cut t k (D.L t *ᵥ v) := by
  unfold inside Family.L Family.part group
  rw [sum_mulVec,sum_mulVec,sum_filter]
  ext j
  rw [cut]
  simp only [Finset.sum_apply,ite_sum_zero,ite_apply,Pi.zero_apply]
  apply sum_congr rfl
  intro i _
  rw [smul_mulVec,Pi.smul_apply]
  by_cases e : R.ofAxis j = R.tag i
  · rw [e]
  · simp [R.on_tag e]

theorem inside_here (v : I → F) : R.Here t k (R.inside t k *ᵥ v) := by
  rw [inside_eq]; exact R.localize _ _ _

theorem inside_input (v : I → F) :
    R.inside t k *ᵥ R.cut t k v = R.inside t k *ᵥ v := by
  unfold inside Family.part
  rw [sum_mulVec,sum_mulVec]
  apply sum_congr rfl
  intro i hi
  have e := (mem_filter.mp hi).2
  have a : R.Linked t k (R.ofAxis (R.hub (R.tag i))) := by rwa [R.own]
  have b : R.Linked t k (R.ofAxis (R.tip i)) := e
  rw [smul_mulVec,smul_mulVec,R.act,R.act,cut,ite_eq_left a,cut,ite_eq_left b]

theorem inner_action (x : I → F) :
    R.inner t k *ᵥ x = x + R.cut t k (D.L t *ᵥ (D.formAt t *ᵥ x)) := by
  rw [inner,add_mulVec,one_mulVec,← mulVec_mulVec,inside_eq]

theorem inner_out {x : I → F} (r : R.Here t k (R.inner t k *ᵥ x)) : R.Here t k x := by
  intro i h
  have e := r i h
  rw [inner_action,Pi.add_apply,cut,ite_eq_right h,add_zero] at e
  exact e

variable {t} (g : D.Generic t)
include g

theorem inner_eq : R.inner t k = (1-R.outside t k*D.B)*D.pass t := by
  have q : (1-D.L t*D.B)*D.pass t = 1 := g.good.ok.right_inv
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc] at q
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc]
  change 1+R.inside t k*D.formAt t = _
  rw [← R.divide t k,Matrix.add_mul] at q
  have h := sub_eq_iff_eq_add.mp q
  exact (by
    change _ = D.pass t - R.outside t k*D.formAt t
    change D.pass t = 1+(R.inside t k*D.formAt t+R.outside t k*D.formAt t) at h
    rw [h,← add_assoc,add_sub_cancel_right])

theorem inner_regular : Regular (R.inner t k) := by
  rw [R.inner_eq k g]
  intro z e
  rw [← mulVec_mulVec] at e
  exact g.good.mreg _ ((g.1 _).ok _ e)

theorem duality : (R.inner t k)ᵀ *ᵥ R.normal t k = D.row t := by
  have h : Good D.B (R.outside t k) := g.1 _
  rw [R.inner_eq k g,normal,h.input,Family.row,g.good.input,
    mulVec_mulVec,← transpose_mul,← Matrix.mul_assoc]
  have q : M D.B (R.outside t k) * (1-R.outside t k*D.B) = 1 := h.ok.left_inv
  rw [q,Matrix.one_mul]
  rfl

end

/-! Removing the feedback inside a component gives a nonzero defining
functional on the original coordinates. -/
section
open Matrix Finset
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {t : U → F} {k : H} {x : I → F}

section

theorem cut_pass (R : Hubs D H) (g : D.Generic t) (k : H) (x : I → F) :
    R.cut t k (D.pass t *ᵥ x) = R.cut t k x + R.inside t k *ᵥ D.formAt t *ᵥ x := by
  rw [Family.pass,g.good.expand,add_mulVec,one_mulVec,← mulVec_mulVec,cut_add,inside_eq]
  rfl

theorem inner_dual (R : Hubs D H) (g : D.Generic t) (k : H) :
    (R.inner t k)ᵀ = 1 + D.formAt t * R.inside t k := by
  have a : Alt (R.inside t k) := (g.1 _).localAlt
  have b : Alt (D.formAt t) := g.good.altP
  rw [inner,transpose_add,transpose_one,transpose_mul,a.transpose,b.transpose,
    Matrix.neg_mul,Matrix.mul_neg,neg_neg]

theorem normal_eq (R : Hubs D H) (g : D.Generic t) (k : H) :
    D.row t = R.normal t k +
      D.formAt t *ᵥ (R.inside t k *ᵥ R.normal t k) := by
  rw [← R.duality k g,R.inner_dual g,add_mulVec,one_mulVec,← mulVec_mulVec]

theorem normal_dot (R : Hubs D H) (g : D.Generic t) (k : H) :
    (R.inside t k *ᵥ R.normal t k) ⬝ᵥ D.row t = 0 := by
  have p : Alt (D.formAt t) := g.good.altP
  rw [R.normal_eq g k,dotProduct_add,p _,add_zero,dotProduct_comm]
  exact (g.1 _).localAlt _

theorem Full.normal_ne (a : R.Full t k) (g : D.Generic t) :
    R.cut t k (R.normal t k) ≠ 0 := by
  intro h
  have e := R.normal_eq g k
  rw [← R.inside_input,h,mulVec_zero,mulVec_zero,add_zero] at e
  have j := congrFun h (R.hub k)
  rw [cut,ite_eq_left (R.home t k)] at j
  exact a ((congrFun e _).trans j)

theorem normal_test (R : Hubs D H) (g : D.Generic t) (k : H) (x : I → F) :
    (R.inner t k *ᵥ x) ⬝ᵥ R.normal t k = x ⬝ᵥ D.row t := by
  rw [← R.duality k g,dotProduct_transpose_mulVec,dotProduct_comm]

theorem pull_normal (R : Hubs D H) (g : D.Generic t) (k : H) (x : I → F) :
    R.inner t k *ᵥ ((R.inner t k)⁻¹ *ᵥ x) = x := by
  rw [mulVec_mulVec,(R.inner_regular k g).right_inv,one_mulVec]

variable [Infinite F]

theorem Full.transfer (a : R.Full t k) (g : D.Generic t) (p : D.Generates t x) :
    R.cut t k (D.pass t *ᵥ x) ⬝ᵥ R.normal t k = 0 := by
  have b := remote_all g a (R.inside_here t k _) (R.normal_dot g k) p
  rw [mulVec_sub,dotProduct_sub,sub_eq_zero] at b
  have h : Alt (R.inside t k) := (g.1 _).localAlt
  have d := R.dot_row g p k
  have m : Alt (D.formAt t) := g.good.altP
  rw [R.normal_eq g k,dotProduct_add,m.skew] at d
  rw [cut_pass _ g,add_dotProduct,dotProduct_comm (R.inside _ _ *ᵥ _),
    h.skew,dotProduct_comm _ (R.inside _ _ *ᵥ _),b]
  exact d

end

/-! The two cases of a component with passive pivot input. -/
section

theorem Line.add {z : I → F} (a : R.Line t k x) (b : R.Line t k z) :
    R.Line t k (x+z) := by
  obtain ⟨i,p⟩ := a.1
  obtain ⟨j,q⟩ := b.1
  exact ⟨⟨i+j,by rw [p,q,add_smul]⟩,fun h => by rw [a.2 h,b.2 h,zero_add]⟩

theorem Line.smul (a : R.Line t k x) (d : F) : R.Line t k (d • x) := by
  obtain ⟨i,p⟩ := a.1
  exact ⟨⟨d*i,by rw [p,smul_smul]⟩,fun h => by rw [a.2 h,smul_zero]⟩

theorem Line.sum {S : Finset U} {v : U → I → F} (a : ∀ i ∈ S, R.Line t k (v i)) :
    R.Line t k (∑ i ∈ S, v i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact ⟨⟨0,by rw [zero_smul]⟩,fun _ => rfl⟩
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (a i (mem_insert_self _ _)).add
      (ih (fun j h => a j (mem_insert_of_mem h)))

variable [Infinite F]

theorem locked_transfer (g : D.Generic t) (b : ¬R.Full t k) (p : D.Generates t x) :
    R.Line t k (R.cut t k (D.pass t *ᵥ x)) := by
  classical
  rw [cut_pass _ g]
  apply ((necessary g R p).2 k b).add
  rw [inside,Family.part,sum_mulVec]
  apply Line.sum
  intro i hi
  rw [smul_mulVec]
  apply Line.smul
  have e := (mem_filter.mp hi).2
  have d := e.locked g b
  have h := g.zero_all (not_ne_iff.mp b) p
  rw [R.act,← d,h,zero_smul,zero_sub]
  refine ⟨⟨_,(neg_smul _ _).symm⟩,fun s => ?_⟩
  rw [g.zero_all (s (R.tip i) d.symm) p,zero_smul,neg_zero]

end

end

end NR53.Skew.Hubs
