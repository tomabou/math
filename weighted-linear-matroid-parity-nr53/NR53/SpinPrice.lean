import NR53.SpinGrade
import NR53.SpinResidual

/-! Symmetric differences of supports and their uniform translations of price and side. -/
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

section

def twist (l : List I) (p : I → ℤ) (j : I) := if j ∈ l then -p j else p j

theorem twist_nil (p : I → ℤ) : twist [] p = p := by ext i; simp [twist]

theorem twist_cons {i : I} {l : List I} (e : i ∉ l) (p : I → ℤ) :
    twist (i::l) p = switch i (twist l p) := by
  ext j
  by_cases h : j = i
  · subst j; simp [twist,switch,e]
  · simp [twist,switch,h]

variable (F) in
def toggle : List I → Op
  | [] => LinearEquiv.refl _ _
  | i::l => (toggle l).trans (flip F i)

theorem toggle_cons (i : I) (l : List I) (x : D) :
    toggle F (i::l) x = flip F i (toggle F l x) := rfl

theorem toggled (l : List I) : Spin (toggle F l) := by
  induction l with
  | nil => exact fun p => ⟨p,fun _ => rfl⟩
  | cons i l h => exact h.chain (flipped _)

theorem from_empty {l : List I} (e : l.Nodup) : toggle F l 1 = term F l := by
  induction l with
  | nil => rfl
  | cons i l h =>
    rw [List.nodup_cons] at e
    rw [toggle_cons,h e.2,flip_apply,term,term,cut_out _ _ _ (fun j u => ?_),add_zero]
    · rfl
    · have r : i ≠ j := fun a => e.1 (a.symm ▸ u)
      simp [coord,axis,r]

theorem turned (a : Exposure p s w b x y) {l : List I} (e : l.Nodup) :
    Exposure (twist l p) (twist l s) (w-weight p l) (b-weight s l)
      (toggle F l x) (toggle F l y) := by
  induction l with
  | nil => simpa [twist_nil,toggle] using a
  | cons i l ih =>
    rw [List.nodup_cons] at e
    rw [twist_cons e.1,twist_cons e.1,toggle_cons,toggle_cons,weight_cons,weight_cons]
    exact (turn (ih e.2) i).change (by simp [twist,e.1]; omega) (by simp [twist,e.1]; omega)

theorem unturned {l : List I} (a : Exposure (twist l p) (twist l s) w b x y) (e : l.Nodup) :
    Exposure p s (w+weight p l) (b+weight s l)
      ((toggle F l).symm x) ((toggle F l).symm y) := by
  induction l generalizing x y w b with
  | nil => simpa [twist_nil,toggle] using a
  | cons i l ih =>
    rw [List.nodup_cons] at e
    rw [twist_cons e.1,twist_cons e.1] at a
    have f := turn a i
    rw [switch_twice,switch_twice] at f
    rw [weight_cons,weight_cons]
    exact (ih f e.2).change (by simp [switch,twist,e.1]; omega) (by simp [switch,twist,e.1]; omega)

end

/-! P.14.5 and P.14.9. The full price filtration and side grading pass through selected equalities and impose entrywise inequalities. -/
section
variable {q t u d : I → ℤ} {X Y : List I}

def Filters (B : Op) (p s q t : I → ℤ) :=
  ∀ ⦃w b : ℤ⦄ ⦃x y : D⦄, Exposure p s w b x y → ∃ z, Exposure q t w b (B x) z

theorem Filters.chain (a : Filters B p s q t) (e : Filters E q t u d) :
    Filters (B.trans E) p s u d := by
  intro w b x y h
  obtain ⟨z,r⟩ := a h
  exact e r

def pivot (B : Op) (X Y : List I) : Op :=
  ((toggle F X).symm.trans B).trans (toggle F Y)

theorem pivot_spin [Fintype I] (h : Spin B) (X Y : List I) : Spin (pivot B X Y) :=
  ((toggled _).reverse.chain h).chain (toggled _)

theorem Filters.pivoted (a : Filters B p s q t) (n : X.Nodup) (m : Y.Nodup)
    (i : weight p X = weight q Y) (j : weight s X = weight t Y) :
    Filters (pivot B X Y) (twist X p) (twist X s) (twist Y q) (twist Y t) := by
  intro w b x y h
  obtain ⟨z,r⟩ := a (unturned h n)
  exact ⟨_,(turned r m).change (by omega) (by omega)⟩

theorem Filters.input (a : Filters B p s q t) (i j : I)
    (e : (form B).val (axis F i) (axis F j) ≠ 0) :
    0 ≤ p i + p j ∧ s i + s j = 0 := by
  obtain ⟨z,r⟩ := a ((Exposure.atom p s (F:=F) i).product (Exposure.atom p s j))
  exact r.scalar.1 (fun m => e (by rw [form_apply,m,zero_div]))

theorem Filters.transfer (a : Filters B p s q t) (i j : I)
    (e : mat B (axis F i) j ≠ 0) : q j ≤ p i ∧ t j = s i := by
  obtain ⟨z,r⟩ := a (Exposure.atom p s (F:=F) i)
  have k : firstVec (B (basisElt F i)) j ≠ 0 := by
    intro m
    apply e
    change (vac (B 1))⁻¹ * firstVec (B (basisElt F i)) j = 0
    rw [m,mul_zero]
  obtain ⟨u,v⟩ := (lower r j).scalar.1 k
  constructor <;> omega

/-! P.14.9. Use the adjugate to prove the reverse price inequality and side preservation. No ordering of the field is used. -/
section
variable [Fintype I] {M L : (I → F) ≃ₗ[F] (I → F)}

theorem permutation {A : Matrix I I F} (h : A.det ≠ 0) :
    ∃ σ : Equiv.Perm I, ∀ i, A (σ i) i ≠ 0 := by
  rw [Matrix.det_apply'] at h
  obtain ⟨σ,_,r⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨σ,fun i => prod_ne_zero_iff.mp (right_ne_zero_of_mul r) i (mem_univ _)⟩

theorem reverse_support (M : (I → F) ≃ₗ[F] (I → F)) (i j : I)
    (g : M.symm (axis F j) i ≠ 0) :
    ∃ σ : Equiv.Perm I, σ i = j ∧ ∀ k, k ≠ i → M (axis F k) (σ k) ≠ 0 := by
  let A := LinearMap.toMatrix' M.toLinearMap
  have inv : A⁻¹ = LinearMap.toMatrix' M.symm.toLinearMap := by
    apply Matrix.inv_eq_left_inv
    unfold A
    rw [← LinearMap.toMatrix'_comp,show M.symm.toLinearMap.comp M.toLinearMap =
      LinearMap.id by ext; simp,LinearMap.toMatrix'_id]
  have r : A⁻¹ i j ≠ 0 := by rw [inv]; exact g
  rw [Matrix.inv_def,Matrix.smul_apply,Matrix.adjugate_apply,smul_eq_mul] at r
  obtain ⟨σ,d⟩ := permutation (right_ne_zero_of_mul r)
  have e : σ i = j := by
    obtain ⟨k,hk⟩ := σ.surjective j
    have a := d k
    rw [hk,Matrix.updateRow_apply,ite_eq_left rfl] at a
    by_cases z : k = i
    · rwa [z] at hk
    · simp [Pi.single_eq_of_ne z] at a
  refine ⟨σ,e,fun k u => ?_⟩
  have a := d k
  have ne : σ k ≠ j := by rw [← e]; exact σ.injective.ne u
  rw [Matrix.updateRow_apply,ite_eq_right ne] at a
  exact a

def Flag (M : (I → F) ≃ₗ[F] (I → F)) (p s q t : I → ℤ) :=
  ∀ i j, M (axis F i) j ≠ 0 → q j ≤ p i ∧ t j = s i

theorem Flag.balanced (g : Flag M p s q t) (v : ∑ i, p i = ∑ i, q i) :
    ∃ σ : Equiv.Perm I, ∀ i, M (axis F i) (σ i) ≠ 0 ∧ q (σ i) = p i ∧ t (σ i) = s i := by
  have a : IsUnit (LinearMap.toMatrix' M.toLinearMap) := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro x y h
    rw [LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec] at h
    exact M.injective h
  rw [Matrix.isUnit_iff_isUnit_det] at a
  obtain ⟨σ,r⟩ := permutation a.ne_zero
  have z := fun i => g i (σ i) (r i)
  refine ⟨σ,fun i => ⟨r i,?_,(z i).2⟩⟩
  exact (Finset.sum_eq_sum_iff_of_le (s:=univ) (fun k _ => (z k).1)).mp
    ((Equiv.sum_comp σ q).trans v.symm) i (mem_univ _)

theorem Flag.reverse (g : Flag M p s q t) (v : ∑ i, p i = ∑ i, q i) :
    Flag M.symm q t p s := by
  intro j i h
  obtain ⟨σ,e,d⟩ := reverse_support M i j h
  have a := fun k (m : k ∈ univ.erase i) => g k (σ k) (d k (mem_erase.mp m).1)
  have b := Finset.sum_le_sum fun k m => (a k m).1
  have c := Finset.sum_congr rfl (fun k m => (a k m).2)
  obtain ⟨τ,r⟩ := g.balanced v
  have w : ∑ k, t k = ∑ k, s k := by
    rw [← Equiv.sum_comp τ]
    exact Finset.sum_congr rfl (fun k _ => (r k).2.2)
  rw [sum_erase_eq_sub (mem_univ i),sum_erase_eq_sub (mem_univ i),Equiv.sum_comp σ,e,v] at b
  rw [sum_erase_eq_sub (mem_univ i),sum_erase_eq_sub (mem_univ i),Equiv.sum_comp σ,e,w] at c
  constructor <;> omega

end

end

end Spin

end NR53.Wedge
