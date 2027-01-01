import Jets

/-! # Equivalence of tests under a change of local basis
and scalar feedback at the input -/

open Filter RankTwo.Interaction
set_option autoImplicit false
noncomputable section
namespace SymbolicRank
variable {I F : Type*} [Field F]

/-- Choose coordinates with b=e and a the projection onto the second
coordinate. -/
theorem chooseFrame (a : V F →ₗ[F] F) (b : V F)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a b = 0) :
    ∃ g : V F ≃ₗ[F] V F, g (e F) = b ∧ ∀ v, a (g v) = v.2 := by
  have nz : ∃ v, a v ≠ 0 := by
    by_contra! h
    exact ha (LinearMap.ext h)
  obtain ⟨w,hw⟩ := nz
  let c := (a w)⁻¹ • w
  have hc : a c = 1 := by simpa [c, smul_eq_mul] using inv_mul_cancel₀ hw
  let g := (LinearMap.toSpanSingleton F (V F) b) ∘ₗ LinearMap.fst F F F +
    (LinearMap.toSpanSingleton F (V F) c) ∘ₗ LinearMap.snd F F F
  have gval (v : V F) : g v = v.1 • b + v.2 • c := rfl
  have ag (v : V F) : a (g v) = v.2 := by
    rw [gval,map_add,map_smul,map_smul,hab,hc]
    simp
  have inj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro v hv
    have h2 : v.2 = 0 := by rw [← ag,hv,map_zero]
    rw [gval,h2,zero_smul,add_zero] at hv
    exact Prod.ext ((smul_eq_zero.mp hv).resolve_right hb) h2
  refine ⟨LinearEquiv.ofInjectiveEndo g inj, ?_, ag⟩
  change g (e F) = b
  simp [gval,e]

abbrev Bases (I F : Type*) [Field F] := I → V F ≃ₗ[F] V F

def batch (g : Bases I F) : Space I F ≃ₗ[F] Space I F :=
  LinearEquiv.piCongrRight g

theorem batch_X (g : Bases I F) (x : I → F) (v : Space I F) :
    batch g (X x v) = X x (batch g v) := by
  funext i
  exact map_smul (g i) _ _

theorem batch_ins [DecidableEq I] (g : Bases I F) (i : I) (v : V F) :
    batch g (ins i v) = ins i (g i v) := by
  funext j
  change g j (ins i v j) = ins i (g i v) j
  by_cases h : j = i
  · subst j
    simp
  · simp [h]

namespace Net

variable [DecidableEq I] {p q r : Net I F}

structure Same (p q : Net I F) : Prop where
  scalar : ∀ S, p.N S ↔ q.N S
  edge : ∀ {S W : I → Prop} {i j : I}, ¬ p.N S →
    (∀ ⦃k⦄, W k → S k) → S i → S j → ¬ W i → ¬ W j → i ≠ j →
    (p.E W i j ↔ q.E W i j)

theorem Same.trans (pq : Same p q) (qr : Same q r) : Same p r where
  scalar S := (pq.scalar S).trans (qr.scalar S)
  edge := by
    intro S W i j zero sub hi hj ni nj ne
    exact (pq.edge zero sub hi hj ni nj ne).trans
      (qr.edge (fun u => zero ((pq.scalar S).mpr u)) sub hi hj ni nj ne)

theorem Same.H (pq : Same p q) {S : I → Prop} {i j : I} (zero : ¬ p.N S)
    (hi : S i) (hj : S j) (ne : i ≠ j) : p.H i j ≠ 0 ↔ q.H i j ≠ 0 := by
  rw [← p.E_nil, ← q.E_nil]
  exact pq.edge zero (by simp [support]) hi hj (by simp [support]) (by simp [support]) ne

section Open
variable [Fintype I] [Infinite F]

omit [DecidableEq I] in
theorem Reach.okBoth {P : (I → F) → Prop} {S : I → Prop}
    (op : OpenLine P) (h : Reach S P) (q : Net I F) :
    ∃ z, On S z ∧ P z ∧ q.OK z :=
  reach_and op q.open_ok h ⟨0,On.zero S,q.OK_zero⟩

theorem commonSame
    (sc : ∀ {x}, p.OK x → q.OK x → (p.h x = 0 ↔ q.h x = 0))
    (ed : ∀ {x i j}, p.OK x → q.OK x →
      p.h x = 0 → (p.move x).row i ((p.move x).b i) = 0 →
      ((p.move x).H i j = 0 ↔ (q.move x).H i j = 0)) : Same p q where
  scalar S := by
    constructor
    · intro h
      obtain ⟨x,hx,⟨op,nz⟩,oq⟩ := Reach.okBoth p.open_scalar h q
      exact ⟨x,hx,oq,fun hz => nz ((sc op oq).mpr hz)⟩
    · intro h
      obtain ⟨x,hx,⟨oq,nz⟩,op⟩ := Reach.okBoth q.open_scalar h p
      exact ⟨x,hx,op,fun hz => nz ((sc op oq).mp hz)⟩
  edge := by
    intro S W i j zero sub hi _ _ _ _
    constructor
    · intro h
      obtain ⟨x,hx,⟨op,nz⟩,oq⟩ := Reach.okBoth (p.open_edge i j) h q
      have ort := orthogonal zero (hx.mono sub) op hi
      exact ⟨x,hx,oq,fun hz => nz ((ed op oq (p.vanishes zero (hx.mono sub) op) ort).mpr hz)⟩
    · intro h
      obtain ⟨x,hx,⟨oq,nz⟩,op⟩ := Reach.okBoth (q.open_edge i j) h p
      have ort := orthogonal zero (hx.mono sub) op hi
      exact ⟨x,hx,op,fun hz => nz ((ed op oq (p.vanishes zero (hx.mono sub) op) ort).mp hz)⟩
end Open

section Basis
variable (p) (g : Bases I F)

def rebase : Net I F where
  C := (batch g).symm.toLinearMap ∘ₗ p.C ∘ₗ (batch g).toLinearMap
  a := p.a ∘ₗ (batch g).toLinearMap
  b := (batch g).symm p.b

omit [DecidableEq I] in
theorem rebase_C (u : Space I F) :
    batch g ((p.rebase g).C u) = p.C (batch g u) :=
  (batch g).apply_symm_apply _

omit [DecidableEq I] in
theorem rebase_b : batch g (p.rebase g).b = p.b := (batch g).apply_symm_apply _

theorem rebase_row (i : I) (v : V F) :
    (p.rebase g).row i v = p.row i (g i v) := by
  change p.a (batch g (ins i v)) = _
  rw [batch_ins]
  rfl

variable {p g} {x : I → F}

omit [DecidableEq I] in
theorem rebase_K (op : p.OK x) (oq : (p.rebase g).OK x) (u : Space I F) :
    batch g ((p.rebase g).K x u) = p.K x (batch g u) := by
  have inter (v : Space I F) :
      batch g ((p.rebase g).D x v) = p.D x (batch g v) := by
    simp only [D,LinearMap.sub_apply,Module.End.one_apply,Module.End.mul_apply,
      map_sub,batch_X,rebase_C]
  have h := inter ((p.rebase g).K x u)
  rw [← Module.End.mul_apply,DK oq,Module.End.one_apply] at h
  exact (show p.K x (batch g u) = _ by
    rw [h,← Module.End.mul_apply,KD op]; rfl).symm

omit [DecidableEq I] in
theorem rebase_R (op : p.OK x) (oq : (p.rebase g).OK x) :
    batch g ((p.rebase g).R x (p.rebase g).b) = p.R x p.b := by
  rw [R,Module.End.mul_apply,rebase_K op oq,batch_X,rebase_b]
  rfl

omit [DecidableEq I] in
theorem rebase_move (op : p.OK x) (oq : (p.rebase g).OK x) :
    (p.rebase g).move x = (p.move x).rebase g := by
  apply Net.ext
  · apply LinearMap.ext
    intro u
    apply (batch g).injective
    change batch g ((p.rebase g).C ((p.rebase g).K x u)) =
      batch g (((p.move x).rebase g).C u)
    rw [rebase_C,rebase_C,rebase_K op oq]
    rfl
  · apply LinearMap.ext
    intro u
    change p.a (batch g ((p.rebase g).K x u)) = _
    rw [rebase_K op oq]
    rfl
  · apply (batch g).injective
    change batch g ((p.rebase g).b + (p.rebase g).C ((p.rebase g).R x (p.rebase g).b)) =
      batch g ((p.move x).rebase g).b
    rw [map_add,rebase_b,rebase_C,rebase_R op oq,rebase_b]
    rfl

theorem rebase_H (p : Net I F) (g : Bases I F) (i j : I) :
    (p.rebase g).H i j = p.H i j := by
  rw [H,rebase_row,block_apply]
  have a := congrFun (p.rebase_C g (ins j ((p.rebase g).b j))) i
  change g i _ = _ at a
  rw [batch_ins] at a
  rw [a,show g j ((p.rebase g).b j) = p.b j from congrFun (p.rebase_b g) j]
  rfl

theorem rebase_same [Fintype I] [Infinite F] (p : Net I F) (g : Bases I F) :
    Same p (p.rebase g) := by
  apply commonSame
  · intro x op oq
    change _ ↔ p.a (batch g ((p.rebase g).R x (p.rebase g).b)) = 0
    rw [rebase_R op oq]
    rfl
  · intro x i j op oq _ _
    rw [rebase_move op oq,rebase_H]

end Basis

section Feedback

variable (p) (g : Space I F →ₗ[F] F) (x : I → F)

def feed : Net I F where
  C := p.C + LinearMap.toSpanSingleton F _ p.b ∘ₗ g
  a := p.a
  b := p.b

omit [DecidableEq I] in
theorem feed_C (u : Space I F) : (p.feed g).C u = p.C u + g u • p.b := rfl

def beta := 1 + g ((p.feed g).R x p.b)

variable {p g x}

omit [DecidableEq I] in
theorem feed_K (op : p.OK x) (oq : (p.feed g).OK x) (v : Space I F) :
    (p.feed g).K x v =
      p.K x v + g ((p.feed g).K x v) • p.R x p.b := by
  let w := (p.feed g).K x v
  have h : p.D x w = v + g w • X x p.b := by
    have e : (p.feed g).D x w = v := LinearMap.congr_fun (DK oq) v
    simp only [D,LinearMap.sub_apply,Module.End.one_apply,Module.End.mul_apply,
      feed_C,map_add,map_smul] at e ⊢
    rw [← sub_sub] at e
    exact sub_eq_iff_eq_add.mp e
  have e := congrArg (p.K x) h
  rw [← Module.End.mul_apply,KD op,Module.End.one_apply,map_add,map_smul] at e
  exact e

omit [DecidableEq I] in
theorem feed_R (op : p.OK x) (oq : (p.feed g).OK x) :
    (p.feed g).R x p.b = p.beta g x • p.R x p.b := by
  have h := feed_K op oq (X x p.b)
  rw [beta,add_smul,one_smul]
  exact h

omit [DecidableEq I] in
theorem beta_nz (op : p.OK x) (oq : (p.feed g).OK x) : p.beta g x ≠ 0 := by
  intro eq
  have h := feed_R op oq
  rw [eq,zero_smul] at h
  simp [beta,h] at eq

omit [DecidableEq I] in
theorem feed_h (op : p.OK x) (oq : (p.feed g).OK x) :
    (p.feed g).h x = p.beta g x * p.h x := by
  change p.a ((p.feed g).R x p.b) = _
  rw [feed_R op oq,map_smul]
  rfl

omit [DecidableEq I] in
theorem feed_b (op : p.OK x) (oq : (p.feed g).OK x) :
    ((p.feed g).move x).b = p.beta g x • (p.move x).b := by
  change p.b + (p.feed g).C ((p.feed g).R x p.b) =
    p.beta g x • (p.b + p.C (p.R x p.b))
  rw [feed_C,add_comm (p.C _),← add_assoc]
  have h : p.b + g ((p.feed g).R x p.b) • p.b = p.beta g x • p.b := by
    rw [beta,add_smul,one_smul]
  rw [h,smul_add,feed_R op oq,map_smul]

omit [DecidableEq I] in
theorem feed_C_move (op : p.OK x) (oq : (p.feed g).OK x) (v : Space I F) :
    ((p.feed g).move x).C v = (p.move x).C v +
      g ((p.feed g).K x v) • (p.move x).b := by
  change (p.feed g).C ((p.feed g).K x v) =
    p.C (p.K x v) + g ((p.feed g).K x v) • (p.b + p.C (p.R x p.b))
  rw [feed_C]
  conv_lhs =>
    lhs
    rw [feed_K op oq,map_add,map_smul]
  rw [smul_add]
  abel

theorem feed_H (op : p.OK x) (oq : (p.feed g).OK x)
    (h0 : p.h x = 0) (i j : I)
    (ort : (p.move x).row i ((p.move x).b i) = 0) :
    ((p.feed g).move x).H i j = p.beta g x * (p.move x).H i j := by
  have eq (v : V F) :
      ((p.feed g).move x).row i v = (p.move x).row i v := by
    change p.a ((p.feed g).K x (ins i v)) = _
    rw [feed_K op oq,map_add,map_smul,← h,h0,smul_zero,add_zero]
    rfl
  rw [H,eq,block_apply,feed_C_move op oq,Pi.add_apply,Pi.smul_apply,map_add,
    map_smul,ort,smul_zero,add_zero,feed_b op oq, Pi.smul_apply,
    map_smul,map_smul,Pi.smul_apply,map_smul]
  rfl

theorem feed_same [Fintype I] [Infinite F] (p : Net I F) (g : Space I F →ₗ[F] F) :
    Same p (p.feed g) := by
  apply commonSame
  · intro x op oq
    simp [feed_h op oq,beta_nz op oq]
  · intro x i j op oq h0 ort
    simp [feed_H op oq h0 i j ort,beta_nz op oq]

end Feedback

end Net
end SymbolicRank

