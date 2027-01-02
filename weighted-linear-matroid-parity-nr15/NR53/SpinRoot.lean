import NR53.SpinPrice
import NR53.RootMinor

/-! Vacuum-annihilating operators determine the pivoted contact matrix without dividing by two. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "P" => (I → F) × Dual F (I → F)
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
namespace Spin
variable {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable [DecidableEq I] {p s : I → ℤ} {w b : ℤ} {x y : Ext F (I → F)}
variable {X : List I} {A : Form F (I → F)} {g : (I → F) × Dual F (I → F)}

section

def vanishes (B : Op) (g : P) := ∀ a, vac (B (act g a)) = 0

omit [DecidableEq I] in
theorem extract (c : vac (B 1) ≠ 0) (h : vanishes B g) (x : V) :
    (form B).val g.1 x = -g.2 x := by
  have e := h (gen F x)
  rw [act,CliffordAlgebra.contractLeft_ι,Algebra.algebraMap_eq_smul_one,
      map_add,map_smul,map_add,map_smul,smul_eq_mul] at e
  rw [form_apply,div_eq_iff c,neg_mul]
  exact eq_neg_of_add_eq_zero_left e

omit [DecidableEq I] in
theorem annihilate (A : Form F (I → F)) (x : V) : vanishes (pairing A) (x,-A.val x) := by
  intro a
  simp [act,A.expand,A.C_cut]

def exchangeAt (i : I) (g : P) : P :=
  g - (g.2 (axis F i) + g.1 i) • (axis F i,coord F i)

theorem exchange_coord (i j : I) (g : P) :
    (exchangeAt i g).1 j = (if j = i then -g.2 (axis F j) else g.1 j) ∧
    -(exchangeAt i g).2 (axis F j) = (if j = i then g.1 j else -g.2 (axis F j)) := by
  by_cases h : j = i
  · subst j
    simp [exchangeAt,axis,coord]
  · simp [exchangeAt,coord,axis,h,Ne.symm h]

theorem commute (i : I) (g : P) (a : D) :
    act (exchangeAt i g) (flip F i a) = -(flip F i (act g a)) := by
  let q : P := (axis F i,coord F i)
  have r : q.2 q.1 = 1 := by simp [q,coord,axis]
  change act (g - (g.2 q.1 + q.2 g.1) • q) (act q a) = -(act q (act g a))
  rw [sub_eq_add_neg,← neg_one_smul F ((_ : F) • q),act_add,act_smul,act_smul,
      square,r,one_smul,neg_one_smul,← polar]
  abel

theorem vanishes.step (e : vanishes B g) (i : I) :
    vanishes ((flip F i).symm.trans B) (exchangeAt i g) := by
  intro a
  obtain ⟨x,rfl⟩ := (flip F i).surjective a
  rw [commute,LinearEquiv.trans_apply,map_neg,LinearEquiv.symm_apply_apply,map_neg,map_neg,
      e x,neg_zero]

def swaps : List I → P → P
  | [],d => d
  | i::l,d => exchangeAt i (swaps l d)

theorem vanishes.switched (e : vanishes B g) (l : List I) :
    vanishes ((toggle F l).symm.trans B) (swaps l g) := by
  induction l with
  | nil => exact e
  | cons i l ih => exact ih.step i

theorem swap_entry (h : X.Nodup) (g : P) (j : I) :
    (swaps X g).1 j = (if j ∈ X then -g.2 (axis F j) else g.1 j) ∧
    -(swaps X g).2 (axis F j) = (if j ∈ X then g.1 j else -g.2 (axis F j)) := by
  induction X with
  | nil => simp [swaps]
  | cons i l ih =>
    rw [List.nodup_cons] at h
    have t := ih h.2
    have b := exchange_coord i j (swaps l g)
    by_cases e : j = i
    · subst j; simp [swaps,b.1,b.2,t.1,t.2,h.1]
    · simp [swaps,b.1,b.2,t.1,t.2,e]

end

/-! P.14.11. The exchanged coordinates satisfy a system of triangular block equations. -/
section
variable [Fintype I] {K N : Matrix I I F}

def physical (A : Form F (I → F)) : Matrix I I F := A.table (axis F)

def rootFlip (A : Form F (I → F)) (X : List I) : Op :=
  (toggle F X).symm.trans (pairing A)

def Equations (K N : Matrix I I F) (X : List I) :=
  ∀ i j, (∑ k, (if k ∈ X then K i k else axis F i k) * N k j) =
    if j ∈ X then axis F i j else K i j

theorem equation (h : X.Nodup) (c : vac (rootFlip A X 1) ≠ 0) :
    Equations (physical A) (physical (form (rootFlip A X))) X := by
  intro i j
  let m : P := (axis F i,-A.val (axis F i))
  let r := swaps X m
  have e := extract c ((annihilate A (axis F i)).switched X) (axis F j)
  have a (k : I) : r.1 k = if k ∈ X then physical A i k else axis F i k := by
    simpa only [m,r,physical,Form.table,Matrix.of_apply,LinearMap.neg_apply,neg_neg] using (swap_entry h m k).1
  have b : -r.2 (axis F j) = if j ∈ X then axis F i j else physical A i j := by
    simpa only [m,r,physical,Form.table,Matrix.of_apply,LinearMap.neg_apply,neg_neg] using (swap_entry h m j).2
  change (form (rootFlip A X)).val r.1 (axis F j) = -r.2 (axis F j) at e
  have z : r.1 = ∑ k, r.1 k • axis F k := by
    ext k; exact (embed_at (f:=id) Function.injective_id r.1 k).symm
  rw [← b,← e,z,map_sum,LinearMap.sum_apply]
  apply sum_congr rfl
  intro k _
  rw [map_smul,LinearMap.smul_apply,a]
  rfl

abbrev Chosen (X : List I) := {i // i ∈ X}
abbrev Rest (X : List I) := {i // i ∉ X}
def corner (K : Matrix I I F) (X : List I) : Matrix (Chosen X) (Chosen X) F :=
  K.submatrix Subtype.val Subtype.val
def cross (K : Matrix I I F) (X : List I) : Matrix (Chosen X) (Rest X) F :=
  K.submatrix Subtype.val Subtype.val
def other (K : Matrix I I F) (X : List I) : Matrix (Rest X) (Rest X) F :=
  K.submatrix Subtype.val Subtype.val

theorem Equations.split (h : Equations K N X) (i j : I) :
    (∑ k : Chosen X, K i k.val * N k.val j) + (if i ∈ X then 0 else N i j) =
    if j ∈ X then axis F i j else K i j := by
  have a : (∑ k : Chosen X, K i k.val * N k.val j) =
      ∑ k, if k ∈ X then K i k * N k j else 0 := by
    refine Fintype.sum_of_injective (fun k : Chosen X => k.val) Subtype.val_injective _ _
      (fun k u => ite_eq_right (fun e => u ⟨⟨k,e⟩,rfl⟩)) (fun k => (ite_eq_left k.property).symm)
  have d : (if i ∈ X then 0 else N i j) =
      ∑ k : I, if k = i then (if i ∈ X then 0 else N i j) else 0 := by simp
  rw [← h,a,d,← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  by_cases e : k = i
  · subst k
    by_cases v : i ∈ X <;> simp [axis,v]
  · by_cases v : k ∈ X <;> simp [axis,v,e]

/-! P.14.11. Solve all four blocks in the physical order, keeping the signs in characteristic two as well. -/
def lowerBlock (K : Matrix I I F) (X : List I) : Matrix (Rest X) (Chosen X) F :=
  K.submatrix Subtype.val Subtype.val

theorem Equations.left (h : Equations K N X) : corner K X * corner N X = 1 := by
  ext i j
  have a := h.split i.val j.val
  rw [ite_eq_left i.property,add_zero,ite_eq_left j.property] at a
  rw [Matrix.mul_apply,Matrix.one_apply]
  change (∑ k : Chosen X, K i.val k.val * N k.val j.val) = _
  rw [a]
  by_cases e : i = j
  · subst i; simp [axis]
  · have w : j.val ≠ i.val := fun m => e (Subtype.ext m.symm)
    simp [axis,e,w]

theorem Equations.regular (h : Equations K N X) : Regular (corner K X) := by
  have e := mul_eq_one_comm.mp h.left
  intro x m
  have t := congrArg ((corner N X).mulVec) m
  rw [mulVec_mulVec,e,one_mulVec,mulVec_zero] at t
  exact t

theorem Equations.right (h : Equations K N X) : cross N X = (corner K X)⁻¹ * cross K X := by
  have a : corner K X * cross N X = cross K X := by
    ext i j
    have u := h.split i.val j.val
    rw [ite_eq_left i.property,add_zero,ite_eq_right j.property] at u
    exact u
  conv => rhs; rw [← a,Matrix.inv_eq_right_inv h.left,← Matrix.mul_assoc,
    mul_eq_one_comm.mp h.left,Matrix.one_mul]

theorem Equations.bottom (h : Equations K N X) (e : Alt K) :
    lowerBlock N X = (cross K X)ᵀ * (corner K X)⁻¹ := by
  ext i j
  have z := h.split i.val j.val
  have d : axis F i.val j.val = 0 := by
    have v : j.val ≠ i.val := fun m => i.property (m ▸ j.property)
    simp [axis,v]
  rw [ite_eq_right i.property,ite_eq_left j.property,d,add_comm,add_eq_zero_iff_eq_neg] at z
  rw [Matrix.inv_eq_right_inv h.left,Matrix.mul_apply]
  change N i.val j.val = _
  rw [z,← Finset.sum_neg_distrib]
  apply sum_congr rfl
  intro b _
  rw [e.entry i.val b.val,neg_mul,neg_neg]
  rfl

theorem Equations.last (h : Equations K N X) (e : Alt K) :
    other N X = other K X + (cross K X)ᵀ * (corner K X)⁻¹ * cross K X := by
  rw [Matrix.mul_assoc,← h.right]
  ext i j
  have z := h.split i.val j.val
  rw [ite_eq_right i.property,ite_eq_right j.property,add_comm,← eq_sub_iff_add_eq,
      sub_eq_add_neg,← Finset.sum_neg_distrib] at z
  rw [Matrix.add_apply,Matrix.mul_apply]
  change N i.val j.val = K i.val j.val + _
  rw [z]
  congr 1
  apply sum_congr rfl
  intro b _
  rw [e.entry i.val b.val,neg_mul,neg_neg]
  rfl

/-! P.14.11 in the original labels. Regularity of the selected block is exactly the necessary nonvanishing test. The scalar identity covers every input. -/
section

omit [Fintype I] in
theorem append (l r : List I) (x : D) :
    toggle F (l++r) x = toggle F l (toggle F r x) := by
  induction l with
  | nil => rfl
  | cons i l h => rw [List.cons_append,toggle_cons,toggle_cons,h]

omit [Fintype I] in
theorem inverse (l : List I) (x : D) :
    (toggle F l).symm x = toggle F l.reverse x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l h =>
    rw [List.reverse_cons,append]
    exact h (flip F i x)

omit [Fintype I] in
theorem criterion (h : X.Nodup) : vac (rootFlip A X 1) ≠ 0 ↔ Regular (corner (physical A) X) := by
  rw [rootFlip,LinearEquiv.trans_apply,pairing_apply,inverse,from_empty (List.nodup_reverse.mpr h)]
  have n : X.attach.reverse.Nodup := by simpa using h
  have f : ∀ i : Chosen X, i ∈ X.attach.reverse := fun i => by simp
  have e := A.paired (axis F ∘ (Subtype.val : Chosen X → I)) n f
  rw [← word_sub,List.map_reverse,show X.attach.map Subtype.val = X by simp] at e
  exact e

structure Principal (X : List I) (K N : Matrix I I F) : Prop where
  top : corner N X = (corner K X)⁻¹
  right : cross N X = (corner K X)⁻¹ * cross K X
  left : lowerBlock N X = (cross K X)ᵀ * (corner K X)⁻¹
  last : other N X = other K X + (cross K X)ᵀ * (corner K X)⁻¹ * cross K X

theorem root (h : X.Nodup) (r : Regular (corner (physical A) X)) :
    ∃ (G : Form F (I → F)) (c : F), c ≠ 0 ∧
      Principal X (physical A) (physical G) ∧
      ∀ a, vac (A.C ((toggle F X).symm a)) = vac (G.C a) * c := by
  have e := criterion h |>.mpr r
  have z := equation h e
  have alt : Alt (physical A) := A.table_alt _
  have t : Spin (rootFlip A X) := (toggled _).reverse.chain (paired _)
  exact ⟨form (rootFlip A X),vac (rootFlip A X 1),e,
    ⟨(Matrix.inv_eq_right_inv z.left).symm,z.right,z.bottom alt,z.last alt⟩,
    vac_factor t e⟩

end

end

end Spin

end NR53.Wedge
