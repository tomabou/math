import NR53.SpinRoot
import NR53.RatioColumn

/-! P.15. The odd cofactor column read from the partial contraction is a kernel vector of a bordered principal block. -/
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
variable [Fintype I] {K N : Matrix I I F}
variable {j k : I} {f : Dual F (I → F)} 

section

def oddMatrix (A : Form F (I → F)) (X : List I) (f : Dual F (I → F)) :=
  border (corner (physical A) X) (fun i : Chosen X => f (axis F i.val))

def oddVector (A : Form F (I → F)) (X : List I) (f : Dual F (I → F)) :=
  let y := rootFlip A X 1
  Skew.cons (vac y) (fun i : Chosen X => response f y i.val)

omit [Fintype I] in
theorem odd_alt : Alt (oddMatrix A X f) :=
  (A.table_alt (fun i : Chosen X => axis F i.val)).border _

theorem odd_test (h : X.Nodup) (z : Option (Chosen X) → F) :
    Regular (border (oddMatrix A X f) z) ↔ z ⬝ᵥ oddVector A X f ≠ 0 := by
  obtain ⟨q,w,rfl⟩ := Skew.split z
  let b : Chosen X → I := Subtype.val
  let r := embed b w
  let d := dotProductEquiv F I r
  have m : d ∘ (axis F ∘ b) = w := by
    rw [show d = dotProductEquiv F I r from rfl,on_axes]
    exact funext (embed_at (f:=b) Subtype.val_injective w)
  let y := rootFlip A X 1
  have a : Skew.cons q w ⬝ᵥ oddVector A X f = sample f d q y := by
    rw [oddVector,dot_cons,sample]
    change q * vac y + w ⬝ᵥ (response f y ∘ b) = _
    rw [dotProduct_comm w,← dot_embed b,dotProduct_comm]
    have e := eval_first d (cut f y)
    exact congrArg (q*vac y + ·) e
  have u : X.attach.reverse.Nodup := by simpa using h
  have t : ∀ i : Chosen X, i ∈ X.attach.reverse := fun i => by simp
  have v := A.test (axis F ∘ b) f d q u t
  rw [m,← word_sub,List.map_reverse,show X.attach.map b = X by simp [b]] at v
  rw [a]
  unfold y rootFlip
  rw [LinearEquiv.trans_apply,pairing_apply,inverse,from_empty (List.nodup_reverse.mpr h)]
  exact v.symm

theorem odd_line (h : X.Nodup) (n : oddVector A X f ≠ 0) :
    KernelLine (oddMatrix A X f) (oddVector A X f) := by
  obtain ⟨i,e⟩ := Function.ne_iff.mp n
  let b := axis F i
  have w : b ⬝ᵥ oddVector A X f ≠ 0 := by rw [show b = axis F i from rfl,axis_dot]; exact e
  have a := (odd_test h b).mpr w
  obtain ⟨k,_⟩ := Cofactor.normalized odd_alt a
  have r := (Cofactor.ratio odd_alt a (odd_test h)).2
  refine ⟨n,?_,fun z g => ?_⟩
  · conv => lhs; rhs; rw [r]
    rw [mulVec_smul,k.kill,smul_zero]
  · obtain ⟨t,rfl⟩ := k.gen z g
    refine ⟨t * (b ⬝ᵥ oddVector A X f)⁻¹,?_⟩
    exact (by rw [mul_smul,show (b ⬝ᵥ oddVector A X f)⁻¹ • oddVector A X f =
      Cofactor.column (oddMatrix A X f) b from (inv_smul_eq_iff₀ w).mpr r])

end

/-! Read a real input coordinate from the bordered kernel column. With the test coordinate first, the tail of the column is minus the vector called z in P.15. -/
section

def raised (A : Form F (I → F)) (X : List I) (f : Dual F (I → F))
    (v : Option (Chosen X) → F) (i : I) :=
  if h : i ∈ X then v (some ⟨i,h⟩)
  else v none * f (axis F i) -
    ∑ j : Chosen X, physical A i j.val * v (some j)

omit [Fintype I] in
theorem raised_smul (x : F) (v : Option (Chosen X) → F) :
    raised A X f (x • v) = x • raised A X f v := by
  ext i
  by_cases e : i ∈ X
  · simp [raised,e]
  · simp only [raised,e,dite_false,Pi.smul_apply,smul_eq_mul,mul_sub,mul_assoc,mul_sum]
    congr 1
    apply sum_congr rfl
    intro j _
    ring

omit [Fintype I] in
theorem blank (h : X.Nodup) (e : j ∉ X) :
    response f (rootFlip A X 1) j = 0 := by
  change vac (cut (coord F j) (cut f _)) = 0
  rw [cut_swap,rootFlip,LinearEquiv.trans_apply,pairing_apply,← A.C_cut,
      inverse,from_empty (List.nodup_reverse.mpr h),term,cut_out _ _ _ (fun k r => ?_),
      map_zero,map_zero,neg_zero,map_zero]
  have n : j ≠ k := fun m => e (m.symm ▸ List.mem_reverse.mp r)
  simp [coord,axis,n]

omit [Fintype I] in
theorem projected (h : X.Nodup) (i : I) :
    A.val (axis F i) (response f (rootFlip A X 1)) =
    ∑ j : Chosen X, physical A i j.val * oddVector A X f (some j) := by
  let v := response f (rootFlip A X 1)
  have e : v = ∑ j : Chosen X, v j.val • axis F j.val := by
    ext k
    change v k = embed (fun i : Chosen X => i.val) (fun i => v i.val) k
    by_cases a : k ∈ X
    · exact (embed_at (f:=fun i : Chosen X => i.val) Subtype.val_injective
        (fun i => v i.val) ⟨k,a⟩).symm
    · rw [embed_out (by intro b eq; exact a (eq.symm ▸ b.property))]
      exact blank h a
  change A.val (axis F i) v = _
  rw [e]
  rw [map_sum]
  apply sum_congr rfl
  intro j _
  rw [map_smul,smul_eq_mul,mul_comm]
  rfl

end

/-! Individual coefficients of a reversed input, with one global sign and a separate sign on the selected coordinates. -/
section

omit [Fintype I] in
theorem commute_all (X : List I) (g : P) (x : D) :
    toggle F X (act g x) = ((-1:F)^X.length) • act (swaps X g) (toggle F X x) := by
  induction X with
  | nil => simp [toggle,swaps]
  | cons i X h =>
    rw [toggle_cons,toggle_cons,h,map_smul,swaps,commute,List.length_cons,pow_succ,
      mul_smul,neg_one_smul,neg_neg]

theorem coordinates {f g : Dual F (I → F)} (e : ∀ i, f (axis F i) = g (axis F i)) : f = g := by
  apply LinearMap.ext
  intro x
  have a : x = ∑ i, x i • axis F i := by
    ext i; exact (embed_at (f:=id) Function.injective_id x i).symm
  rw [a,map_sum,map_sum]
  exact sum_congr rfl (fun i _ => by rw [map_smul,map_smul,e])

theorem swap_basis (h : X.Nodup) (i : I) :
    swaps X (axis F i,0) =
      if i ∈ X then (0,-coord F i) else (axis F i,0) := by
  have k := swap_entry h (axis F i,0)
  split
  next a =>
    apply Prod.ext
    · ext j
      by_cases q : j = i
      · subst j; simp [(k i).1,a]
      · rw [(k j).1]; simp [axis,q]
    · apply coordinates
      intro j
      apply neg_injective
      rw [(k j).2]
      by_cases q : j = i
      · subst j; simp [a,coord,axis]
      · simp [axis,q,coord,Ne.symm q]
  next a =>
    apply Prod.ext
    · ext j
      by_cases q : j = i
      · subst j; simp [(k i).1,a]
      · rw [(k j).1]; simp [axis,q]
    · apply coordinates
      intro j
      apply neg_injective
      rw [(k j).2]
      by_cases q : j = i
      · subst j; simp [a]
      · simp [axis,q]

theorem signed (h : X.Nodup) (i : I) :
    (toggle F X).symm (basisElt F i) = ((-1:F)^X.length) •
      (if i ∈ X then -cut (coord F i) ((toggle F X).symm 1)
       else basisElt F i * ((toggle F X).symm 1)) := by
  have r := commute_all X.reverse (axis F i,0) 1
  rw [swap_basis (List.nodup_reverse.mpr h),List.length_reverse,
    ← inverse,← inverse] at r
  by_cases u : i ∈ X <;> simpa [act,u,basisElt] using r

end

/-! P.15.2 from a single kernel line, with the common sign determined by the number of reversed axes. -/
def signal (A : Form F (I → F)) (X : List I) (f : Dual F (I → F)) (i : I) :=
  vac (cut f (rootFlip A X (basisElt F i)))

theorem signal_eq (h : X.Nodup) (i : I) :
    signal A X f i = (-1:F)^X.length * raised A X f (oddVector A X f) i := by
  rw [signal,rootFlip,LinearEquiv.trans_apply,pairing_apply,signed h,map_smul,map_smul,
      map_smul,smul_eq_mul,raised]
  by_cases e : i ∈ X
  · rw [ite_eq_left e,dite_eq_left e,map_neg,A.C_cut,map_neg,cut_swap,neg_neg]
    rfl
  · rw [ite_eq_right e,dite_eq_right e,basisElt,A.expand,map_add,cut_gen,map_add,map_sub,
        map_mul,vac_gen,zero_mul,sub_zero,map_smul,smul_eq_mul,cut_swap,map_neg,
        ← projected h,show A.val (axis F i) (response f (rootFlip A X 1)) =
          vac (cut (A.val (axis F i)) (cut f (rootFlip A X 1))) from
          eval_first _ _,mul_comm (f _),sub_eq_add_neg]
    rfl

theorem odd_injective (h : X.Nodup) (u : signal A X f ≠ 0) :
    oddVector A X f ≠ 0 := by
  intro m
  apply u
  ext i
  rw [signal_eq h,m]
  by_cases e : i ∈ X <;> simp [raised,e]

theorem line (h : X.Nodup) (u : signal A X f ≠ 0) :
    KernelLine (oddMatrix A X f) (oddVector A X f) ∧
      ∀ z, oddMatrix A X f *ᵥ z = 0 → z ≠ 0 →
        ∃ d : F, d ≠ 0 ∧ raised A X f z = d • signal A X f := by
  have r := odd_line h (odd_injective h u)
  refine ⟨r,fun z m e => ?_⟩
  obtain ⟨s,rfl⟩ := r.gen z m
  have a : s ≠ 0 := fun k => e (by rw [k,zero_smul])
  have b : (-1:F)^X.length ≠ 0 := by simp
  refine ⟨s / (-1:F)^X.length,div_ne_zero a b,?_⟩
  ext i
  rw [raised_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,signal_eq h,
      ← mul_assoc,div_mul_cancel₀ _ b]

end Spin

end NR53.Wedge
