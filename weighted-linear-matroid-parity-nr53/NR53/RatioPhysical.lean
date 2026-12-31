import NR53.RatioColumn
import NR53.ZeroSlack
import NR53.Rebase

/-! Encoding each child's scalar and direction with two consecutive
coordinates. The private contact contracts once within the child. The
same scale multiplies both scalar and direction. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Cofactor
open Matrix Finset Module Skew Wedge
variable {F I J U : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype U] [DecidableEq U]

section

def slots (g : U → F) : Matrix (U × Bool) (U × Bool) F :=
  Matrix.of fun i j => if i.1=j.1 then
    (if i.2=j.2 then 0 else if i.2 then -g i.1 else g i.1) else 0

theorem slots_alt (g : U → F) : Alt (slots g) := by
  apply Skew.alt_of_entries
  · intro i;simp [slots]
  · rintro ⟨i,b⟩ ⟨j,c⟩
    by_cases e : i=j
    · subst j; cases b <;> cases c <;> simp [slots]
    · simp [slots,e,Ne.symm e]

def pair (g : U → F) (v : U × Bool → I → F) (i : U) : Ext F (I → F) :=
  g i • (1 : Ext F (I → F)) + gen F (v (i,false)) * gen F (v (i,true))

def product (g : U → F) (v : U × Bool → I → F) : List U → Ext F (I → F)
  | [] => 1
  | i::l => pair g v i * product g v l

theorem misses (g : U → F) {i : U} (b : Bool) {l : List U} (h : i ∉ l) :
    cut ((matrixForm (slots_alt g)).val (axis F (i,b))) (word F (axis F) (doubleList l)) = 0 := by
  apply cut_out
  rintro ⟨j,c⟩ p
  have ne : i ≠ j := fun e => h (e.symm ▸ (mem_double l j c).mp p)
  rw [matrix_at]
  simp [slots,ne]

theorem contract (g : U → F) {l : List U} (u : l.Nodup) :
    (matrixForm (slots_alt g)).C (word F (axis F) (doubleList l)) = product g (axis F) l := by
  induction l with
  | nil => simp [word,doubleList,product]
  | cons i l ih =>
    obtain ⟨h,p⟩ := List.nodup_cons.mp u
    rw [doubleList,word,word,Form.expand,Form.expand,← Form.C_cut,misses _ _ h,map_zero,
      add_zero,cut_gen,matrix_at,← Form.C_cut,misses _ _ h,map_zero,mul_zero,sub_zero,ih p]
    simp only [slots,of_apply,ite_true,Bool.false_eq_true,ite_false,product,pair,add_mul,
      smul_mul_assoc,one_mul,mul_assoc,add_comm]

omit [Fintype I] [DecidableEq I] in
theorem transport (g : U → F) (v : U × Bool → I → F) (l : List U) :
    Wedge.push (extend v) (product g (axis F) l) = product g v l := by
  induction l with
  | nil => simp [product]
  | cons i l ih =>
    simp only [product,pair,map_mul,map_add,map_smul,map_one,push_gen,extend_axis,ih]

def combined (A : Form F (I → F)) (g : U → F) (v : U × Bool → I → F) :=
  (matrixForm (slots_alt g)).plus (A.pull (extend v))

omit [Fintype I] [DecidableEq I] in
theorem contact (A : Form F (I → F)) (g : U → F) (v : U × Bool → I → F) :
    (combined A g v).table (axis F) = slots g + A.table v := by
  ext i j
  simp only [combined,Form.table,of_apply,Form.plus,LinearMap.add_apply,
    matrix_at,Form.pull,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.comp_apply,extend_axis,
    Matrix.add_apply]

omit [Fintype I] [DecidableEq I] in
theorem transform (A : Form F (I → F)) (g : U → F) (v : U × Bool → I → F)
    {l : List U} (u : l.Nodup) :
    A.C (product g v l) = Wedge.push (extend v)
      ((combined A g v).C (word F (axis F) (doubleList l))) := by
  rw [← transport,Form.natural,combined,Form.combine,contract _ u]

end

/-! Returning from local coordinates to the actual directions.
The scalar and every physical entry are divided by the same successful
test value, even when some or all child vectors vanish. -/
section

def project (v : J → I → F) (d : I → F) : J → F :=
  fun j => d ⬝ᵥ v j

omit [DecidableEq I] [DecidableEq J] in
theorem project_dot (v : J → I → F) (z : I → F) (y : J → F) :
    z ⬝ᵥ extend v y = project v z ⬝ᵥ y := by
  change dotProduct z (∑ i, y i • v i) = _
  rw [dotProduct_sum]
  conv_rhs => unfold dotProduct
  apply sum_congr rfl
  intro i _
  rw [dotProduct_smul,smul_eq_mul,mul_comm];rfl

theorem project_read (v : J → I → F) (d : I → F) (x : Ext F (J → F)) :
    response (dotProductEquiv F I d) (Wedge.push (extend v) x) =
      extend v (response (dotProductEquiv F J (project v d)) x) := by
  have e : (dotProductEquiv F I d).comp (extend v) = dotProductEquiv F J (project v d) := by
    apply LinearMap.ext
    intro y
    exact project_dot v d y
  rw [response,LinearMap.comp_apply,cut_push,e,first_push];rfl

def transfer (v : J → I → F) (x : Option J → F) : Option I → F :=
  Skew.cons (x none) (extend v (x ∘ some))

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem transfer_scale (v : J → I → F) (c : F) (x : Option J → F) :
    transfer v (c • x) = c • transfer v x := by
  have e : (c • x) ∘ some = c • (x ∘ some) := rfl
  rw [transfer,e,map_smul]
  ext (_|_) <;> rfl

theorem transfer_read (v : J → I → F) (d : I → F) (x : Ext F (J → F)) :
    read d (Wedge.push (extend v) x) = transfer v (read (project v d) x) := by
  rw [read,vac_push,project_read];rfl

omit [DecidableEq I] [DecidableEq J] in
theorem transfer_dot (v : J → I → F) (z : I → F) (q : F) (x : Option J → F) :
    Skew.cons q z ⬝ᵥ transfer v x = Skew.cons q (project v z) ⬝ᵥ x := by
  obtain ⟨a,y,rfl⟩ := Skew.split x
  change Skew.cons q z ⬝ᵥ Skew.cons a (extend v y) = _
  rw [dot_cons,dot_cons,project_dot]

def merged (A : Form F (I → F)) (g : U → F) (v : U × Bool → I → F) :=
  slots g + A.table v

def inside (A : Form F (I → F)) (g : U → F) (v : U × Bool → I → F) (d : I → F) :=
  border (merged A g v) (project v d)

def up (A : Form F (I → F)) (g : U → F) (v : U × Bool → I → F) (d z : I → F) :=
  transfer v (column (inside A g v d) (Skew.cons 0 (project v z)))

theorem physical (A : Form F (I → F)) (g : U → F) (v : U × Bool → I → F)
    {l : List U} (u : l.Nodup) (h : ∀ i, i ∈ l) (d z : I → F)
    (r : Test (merged A g v) (project v d) (project v z) 0) :
    let y := read d (A.C (product g v l))
    Skew.cons 0 z ⬝ᵥ y ≠ 0 ∧ y = (Skew.cons 0 z ⬝ᵥ y) • up A g v d z ∧
      Skew.cons 0 z ⬝ᵥ up A g v d z = 1 := by
  have l' (x : U × Bool) : x ∈ doubleList l := (mem_double _ _ _).mpr (h _)
  have ar : Alt (merged A g v) := (slots_alt g).add (A.table_alt v)
  have rc : Test ((combined A g v).table (axis F)) (project v d) (project v z) 0 := by
    rw [contact];exact r
  obtain ⟨ne,eq⟩ := read_ratio _ _ _ (nodup_double u) l' rc
  rw [contact] at eq
  dsimp only
  rw [transform A g v u,transfer_read,transfer_dot]
  refine ⟨ne,?_,?_⟩
  · exact (congrArg (transfer v) eq).trans (transfer_scale v _ _)
  · rw [up,transfer_dot]
    exact (normalized (ar.border _) r).2

end

end NR53.Cofactor
