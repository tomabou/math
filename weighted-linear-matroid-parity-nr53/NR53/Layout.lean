import NR53.Hubs
import NR53.TwoPivot

/-! A rank-two change of the feedback parameter is also a rank-two
change of the alternating form including the input and test coordinates. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew
section
open Matrix
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
  {A A' : Matrix I I F} {c c' : I → F} {a : F} {i j : I}

def delta (A : Matrix I I F) (i j : I) (a : F) :=
  A - a • biv (A i) (A j)

omit [DecidableEq I] in
theorem delta_border (h : Alt A) (p : A' = delta A i j a)
    (q : ∀ k, c' k = c k + a * (A k i * c j - A k j * c i)) :
    border A' c' = delta (border A c) (some i) (some j) a := by
  subst A'
  ext (k|k) (l|l) <;>
    simp only [delta,border,biv,of_apply,Matrix.sub_apply,Matrix.smul_apply,
      smul_eq_mul,vecMulVec_apply]
  · ring
  · rw [q,h.entry _ i,h.entry _ j]; ring
  · rw [q,h.entry _ i,h.entry _ j]; ring

theorem delta_mul (h : Alt A) :
    A + a • (A * biv (axis F i) (axis F j) * A) = delta A i j a := by
  apply mulVec_injective
  funext x
  rw [add_mulVec,delta,sub_mulVec,smul_mulVec,smul_mulVec,
    ← mulVec_mulVec,← mulVec_mulVec,biv_action,biv_action,
    axis_dot,axis_dot,mulVec_sub,mulVec_smul,mulVec_smul]
  ext k
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    show (A *ᵥ axis F i) k = A k i from dot_axis _ _,
    show (A *ᵥ axis F j) k = A k j from dot_axis _ _]
  rw [h.entry k i,h.entry k j]
  rw [show (A *ᵥ x) k = A k ⬝ᵥ x from rfl]
  change A k ⬝ᵥ x + a * ((A j ⬝ᵥ x)*(-A i k)-(A i ⬝ᵥ x)*(-A j k)) = _
  ring

theorem delta_vec (A : Matrix I I F) (c : I → F) (i j k : I) :
    (A *ᵥ biv (axis F i) (axis F j) *ᵥ c) k =
      A k i * c j - A k j * c i := by
  rw [biv_action,axis_dot,axis_dot,mulVec_sub,mulVec_smul,mulVec_smul]
  change c j * (A k ⬝ᵥ axis F i) - c i * (A k ⬝ᵥ axis F j) = _
  rw [dot_axis,dot_axis,mul_comm,mul_comm (c i)]

def readout (B L : Matrix I I F) (c z : I → F) :=
  border (border (P B L) (y B L c)) (cons (-(z ⬝ᵥ w B L c)) (y B L z))

theorem Good.alt_readout {B L : Matrix I I F} (g : Good B L) (c z) :
    Alt (readout B L c z) := (g.altP.border _).border _

def old (x : I) : Option (Option I) := some (some x)

theorem Good.delta {B L J : Matrix I I F} {b r : F} (g : Good B L)
    (m : J = biv (axis F i) (axis F j))
    (e : J*P B L*J = b • J) (v : r*(1+a*b)=a) (c z : I → F) :
    readout B (L+r • J) c z = Skew.delta (readout B L c z) (old i) (old j) a := by
  subst J
  obtain ⟨_,_,p,u⟩ := g.shift (biv_alt _ _) e v
  rw [delta_mul g.altP] at p
  apply delta_border (g.altP.border _)
  · apply delta_border g.altP p
    intro k
    rw [(u c).2,Pi.add_apply,Pi.smul_apply,delta_vec]; rfl
  · rintro (_|k)
    · simp only [cons_head,cons_tail,border,of_apply,(u c).1,dotProduct_add,dotProduct_smul,
        smul_eq_mul]
      have t : z ⬝ᵥ M B L *ᵥ biv (axis F i) (axis F j) *ᵥ y B L c =
          y B L z ⬝ᵥ biv (axis F i) (axis F j) *ᵥ y B L c := by
        rw [g.input z,dotProduct_comm ((M B L)ᵀ *ᵥ z),dotProduct_transpose_mulVec]
      rw [t,biv_action,dotProduct_sub,dotProduct_smul,dotProduct_smul,dot_axis,dot_axis,
        axis_dot,axis_dot,smul_eq_mul,smul_eq_mul]; ring
    · simp only [cons_tail,border,of_apply,(u z).2,Pi.add_apply,Pi.smul_apply,
        smul_eq_mul,delta_vec]

end

/-! One-edge deletion and extension, including both directions of
the regularity test for an arbitrary external list of coordinates. -/
section
open Matrix Filter
variable {F I V : Type} [Field F] [Fintype I] [Fintype V]
  {A : Matrix I I F}

def push (i j : I) (f : V → I) : Option (Option V) → I
  | none => j
  | some none => i
  | some (some k) => f k

omit [Fintype V] in
theorem Alt.attach (h : Alt A) (i : I) (f : V → I) :
    A.submatrix (fun x : Option V => x.elim i f) (fun x : Option V => x.elim i f) =
      Skew.border (A.submatrix f f) (A i ∘ f) := by
  ext (_|k) (_|l)
  · exact h.diagonal i
  · rfl
  · exact h.entry _ _
  · rfl

theorem Alt.test_push (h : Alt A) (i j : I) (f : V → I) :
    Test (A.submatrix f f) (A i ∘ f) (A j ∘ f) (A j i) ↔
      Regular (A.submatrix (push i j f) (push i j f)) := by
  let k := fun x : Option V => x.elim i f
  have q : push i j f = fun x => x.elim j k := by ext (_|_|_); all_goals rfl
  have v : A j ∘ k = cons (A j i) (A j ∘ f) := by ext (_|_); all_goals rfl
  rw [q,h.attach,v,show A.submatrix k k = _ from h.attach i f]; rfl

omit [Fintype I] [Fintype V] in
theorem delta_sub (A : Matrix I I F) (i j : I) (a : F) (f : V → I) :
    (delta A i j a).submatrix f f =
      A.submatrix f f - a • biv (A i ∘ f) (A j ∘ f) := rfl

theorem Alt.peel (h : Alt A) {i j : I} {a : F} {f : V → I}
    (q : Regular ((delta A i j a).submatrix f f)) :
    Regular (A.submatrix f f) ∨ Regular (A.submatrix (push i j f) (push i j f)) := by
  rw [← h.test_push]
  rw [delta_sub] at q
  exact expand_pair (h.pull f) _ q

theorem Alt.extend (h : Alt A) {i j : I} {f : V → I}
    (q : Regular (A.submatrix f f) ∨ Regular (A.submatrix (push i j f) (push i j f))) :
    ∀ᶠ a in cofinite, Regular ((delta A i j a).submatrix f f) := by
  rw [← h.test_push] at q
  simp only [delta_sub]
  exact generic_pair (h.pull f) q

variable [DecidableEq I] {B L J : Matrix I I F} {b r : F}

theorem Regular.left {N : Matrix I I F} (h : Regular (L*N)) : Regular L := by
  apply Regular.of_right (R := N*(L*N)⁻¹)
  rw [← Matrix.mul_assoc,h.right_inv]

theorem Good.solve (g : Good B L) (q : Good B (L+r • J))
    (ne : J ≠ 0) (e : J*P B L*J = b • J) : ∃ a, r*(1+a*b) = a := by
  have p := q.ok
  rw [g.factor] at p
  have v := p.left
  have h : 1-r*b ≠ 0 := by
    intro z
    have u : (1-(r • J)*P B L)*J = 0 := by
      rw [Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.smul_mul,
        e,smul_smul,sub_eq_zero.mp z |>.symm,one_smul,sub_self]
    apply ne
    have m := congrArg (fun N => (1-(r • J)*P B L)⁻¹*N) u
    rw [← Matrix.mul_assoc,v.left_inv,Matrix.one_mul,Matrix.mul_zero] at m
    exact m
  refine ⟨r/(1-r*b),?_⟩
  field_simp
  ring

end

/-! Restrict free parameters to a subset. Erasing a parameter
preserves firmness because it was required on every subset. -/
section
open Matrix Filter Finset
variable {F I V U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype V] [Fintype U] {D : Family F I U} {t : U → F}

namespace Family
def display (D : Family F I U) (z : I → F) (t : U → F) :=
  readout D.B (D.L t) D.c z

def Exposed (D : Family F I U) (z : I → F) (s : Finset U)
    (f : V → Option (Option I)) :=
  ∃ t, (∀ j, j ∉ s → t j = 0) ∧ D.Firm t ∧ Regular ((D.display z t).submatrix f f)

variable [DecidableEq U]

omit [Fintype U] in
theorem Firm.erase (g : D.Firm t) (i : U) : D.Firm (Function.update t i 0) := by
  intro s
  suffices D.part (Function.update t i 0) s = D.part t (s.erase i) by
    rw [this]
    exact g _
  unfold part
  calc
    _ = ∑ j ∈ s.erase i, Function.update t i 0 j • D.J j := by
      symm
      apply sum_subset (erase_subset i s)
      intro j hj a
      have q : j = i := by by_contra e; exact a (mem_erase.mpr ⟨e,hj⟩)
      simp [q]
    _ = _ := by
      apply sum_congr rfl
      intro j a
      rw [Function.update_of_ne (mem_erase.mp a).1]

omit [DecidableEq I] in
theorem L_inc (D : Family F I U) (t : U → F) (i : U) (r : F) :
    D.L (t+Pi.single i r) = D.L t+r • D.J i := by simp [L,part_move]

omit [DecidableEq I] [Fintype U] in
theorem update_inc (t : U → F) (i : U) :
    t = Function.update t i 0 + Pi.single i (t i) := by
  ext j
  by_cases h : j = i <;> simp [h]

end Family
namespace Hubs
variable (R : Hubs D H) {s : Finset U} {i : U} {z : I → F}
  {f : V → Option (Option I)}

def addPair (i : U) (f : V → Option (Option I)) :=
  push (old (R.tip i)) (old (R.hub (R.tag i))) f

include R in
omit [Fintype U] in
theorem nonzero (i : U) : D.J i ≠ 0 := by
  have p := R.diff i
  intro v
  have e := congrArg (fun A : Matrix I I F => A (R.tip i) (R.hub (R.tag i))) v
  rw [R.direction] at e
  simp [biv,vecMulVec,axis,tag,Pi.single_apply,Ne.symm p] at e

variable [DecidableEq U]

theorem remove (q : D.Exposed z (insert i s) f) :
    D.Exposed z s f ∨ D.Exposed z s (R.addPair i f) := by
  obtain ⟨t,c,g,h⟩ := q
  let u := Function.update t i 0
  have k : ∀ j, j ∉ s → u j = 0 := by
    intro j hj
    by_cases e : j = i
    · simp [u,e]
    · rw [show u j = t j from Function.update_of_ne e ..]
      exact c j (by simp [e,hj])
  have d : D.Firm u := g.erase i
  have m := g.good
  unfold Family.display at h
  have l : D.L t = D.L u+t i • D.J i :=
    (congrArg D.L (Family.update_inc t i)).trans (D.L_inc _ _ _)
  rw [l] at m h
  obtain ⟨b,e⟩ := (D.dir i).loop d.good.altP
  obtain ⟨a,v⟩ := d.good.solve m (R.nonzero i) e
  rw [d.good.delta (R.direction i) e v] at h
  rcases (d.good.alt_readout _ _).peel h with q|q
  · exact Or.inl ⟨u,k,d,q⟩
  · exact Or.inr ⟨u,k,d,q⟩

variable [Infinite F]

theorem include_pair (h : D.Firm t) (p : ∀ j, j ∉ s → t j = 0)
    (q : Regular ((D.display z t).submatrix (R.addPair i f) (R.addPair i f))) :
    D.Exposed z (insert i s) f := by
  obtain ⟨b,e⟩ := (D.dir i).loop h.good.altP
  have m := (h.good.alt_readout D.c z).extend (i := old (R.tip i))
    (j := old (R.hub (R.tag i))) (f := f) (Or.inr q)
  have nz := (Poly.affine 1 b).nz (t := 0) (by simp)
  obtain ⟨a,r,g,v⟩ := (m.and ((h.vary i b).and nz)).exists
  refine ⟨_,?_,g,?_⟩
  · intro j hj
    simp only [mem_insert,not_or] at hj
    simp [p j hj.2,hj.1]
  · unfold Family.display
    rw [Family.L_inc,h.good.delta (R.direction i) e (div_mul_cancel₀ a v)]
    exact r

theorem exposed_insert :
    D.Exposed z (insert i s) f ↔ D.Exposed z s f ∨ D.Exposed z s (R.addPair i f) := by
  refine ⟨R.remove,?_⟩
  rintro (⟨t,p,g,h⟩|⟨t,p,g,h⟩)
  · exact ⟨t,fun j hj => p j (fun a => hj (mem_insert_of_mem a)),g,h⟩
  · exact R.include_pair g p h

end Hubs

end

/-! Move the two newly inserted coordinates across an arbitrary
prefix of edges. Regularity is invariant under this permutation. -/
section
open Matrix Finset
variable {F I V K U : Type} [Field F] [Fintype V] [Fintype K]

theorem relabel (A : Matrix I I F) (f : V → I) (g : K → I)
    (e : K ≃ V) (h : ∀ x, f (e x) = g x) :
    Regular (A.submatrix f f) ↔ Regular (A.submatrix g g) := by
  classical
  rw [show g = f ∘ e from (funext h).symm,← submatrix_submatrix,regular_iff,
    regular_iff,isUnit_iff_isUnit_det,isUnit_iff_isUnit_det,det_submatrix_equiv_self]

abbrev Ports (S : Finset U) := ↥S × Bool

variable [DecidableEq U] {S : Finset U} {i : U}

def addIndex (i : U) (S : Finset U) :
    Ports S ⊕ Option (Option V) → Ports (insert i S) ⊕ V
  | .inl (j,b) => .inl (⟨j.1,mem_insert_of_mem j.2⟩,b)
  | .inr none => .inl (⟨i,mem_insert_self ..⟩,true)
  | .inr (some none) => .inl (⟨i,mem_insert_self ..⟩,false)
  | .inr (some (some k)) => .inr k

theorem addIndex_bij (h : i ∉ S) :
    Function.Bijective (addIndex (V := V) i S) := by
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨?_,by simp [Ports,card_insert_of_notMem h]; omega⟩
  rintro (⟨⟨j,hj⟩,b⟩|k)
  · rcases mem_insert.mp hj with rfl|a
    · cases b
      · exact ⟨.inr (some none),rfl⟩
      · exact ⟨.inr none,rfl⟩
    · exact ⟨.inl (⟨j,a⟩,b),rfl⟩
  · exact ⟨.inr (some (some k)),rfl⟩

def noPorts : V ≃ Ports (∅ : Finset U) ⊕ V where
  toFun := Sum.inr
  invFun := Sum.elim (fun y => False.elim (notMem_empty _ y.1.2)) id
  left_inv _ := rfl
  right_inv := by
    rintro (j|k)
    · exact False.elim (notMem_empty _ j.1.2)
    · rfl

omit [Fintype V] [Fintype K] in
theorem subset_cases {T : Finset U} (h : T ⊆ insert i S) :
    T ⊆ S ∨ ∃ W ⊆ S, T = insert i W := by
  by_cases p : i ∈ T
  · right
    refine ⟨T.erase i,?_,(insert_erase p).symm⟩
    intro j a
    exact (mem_insert.mp (h (mem_erase.mp a).2)).resolve_left (mem_erase.mp a).1
  · left
    intro j a
    exact (mem_insert.mp (h a)).resolve_left (by rintro rfl; exact p a)

end

end NR53.Skew
