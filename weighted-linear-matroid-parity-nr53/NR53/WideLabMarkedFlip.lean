import NR53.WideLabCompact

/-! D.1. Only equal-price columns of the stored invertible matrix participate in the equality calculation. Strict contacts do not enter it. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
local notation "Iso" => (I → F) ≃ₗ[F] (I → F)
variable {p s q t : I → ℤ} {L : Set I} {a b i j k : I}
  {w d l : ℤ} {x y : Ext F (I → F)}
  {B G C H : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {A Z : Form F (I → F)}
  {v : I → F} {P : FamilyOut F I}
variable {f g : Dual F (I → F)} {M N : (I → F) ≃ₗ[F] (I → F)}

section
variable {T : Set I}

theorem Strict.zero (r : Strict p s Z) : exactForm p Z = emptyForm F I := by
  apply Contacts.physical_unique
  ext i j
  change (exactForm p Z).val (axis F i) (axis F j) = 0
  rw [exactForm,matrix_at,tightMatrix,Matrix.of_apply]
  split
  next e => by_contra d;have := (r i j d).1;omega
  rfl

theorem Strict.exposure (r : Strict p s Z) (e : Exposure p s w d x y) :
    Exposure p s w d (Z.C x) y := by
  have a := e.contract r.legal.zero_slack
  change Exposure p s w d (Z.C x) ((exactForm p Z).C y) at a
  rwa [r.zero,empty_action] at a

def sameLevel (a b : I) (p : I → ℤ) (M : Iso) : D →ₗ[F] D :=
  (flip F b).toLinearMap.comp
    ((push (level M (switch a p) (switch a p))).toLinearMap.comp (flip F a).toLinearMap)

theorem Compact.leading (r : Compact L T p s a b M Z G) :
    G.toLinearMap = sameLevel a b p M := by
  apply term_ext
  intro X
  have e := Exposure.of_term (F:=F) p s X
  have z := turn (r.strict.exposure (r.order.law (turn e a))) b
  exact identical (r.held.law e) (z.change (by unfold gap;ring) (by unfold gap;ring))

theorem Compact.level_entry (r : Compact L T p s a b M Z G) (i j : I) :
    level M (switch a p) (switch a p) (axis F i) j =
      if switch a p j = switch a p i ∧ switch a s j = switch a s i
      then M (axis F i) j else 0 := by
  rw [level_apply]
  by_cases u : M (axis F i) j = 0
  · simp [u]
  simp [(r.order i j u).2]

theorem Compact.level_unit (r : Compact L T p s a b M Z G) :
    Function.Bijective (level M (switch a p) (switch a p)) :=
  r.order.equivalence rfl

/-! D.1 and D.3. The one-vector stored at a hub carries the vacuum and every tight two-axis coefficient simultaneously. -/

theorem unpack (a : I) (v : I → F) :
    flip F a (gen F v) = v a • (1:D) + basisElt F a * gen F v := by
  rw [flip_apply,CliffordAlgebra.contractLeft_ι,add_comm,Algebra.algebraMap_eq_smul_one]
  rfl

end

/-! D.4. Insert one mandatory axis. The linear map forgets the old axis and maps the new slot to it. No principal minor is required to be invertible. -/
section
variable {z z' : I} {W X Y : List I}
  {P₀ P₁ : (I → F) →ₗ[F] (I → F)}

theorem push_comp (P₀ P₁ : (I → F) →ₗ[F] (I → F)) (x : D) :
    push (P₁.comp P₀) x = push P₁ (push P₀ x) := by
  induction x using Wedge.induction with
  | scalar => rw [AlgHom.commutes,AlgHom.commutes,AlgHom.commutes]
  | add _ _ h g => rw [map_add,map_add,map_add,h,g]
  | left _ _ h => rw [map_mul,map_mul,map_mul,push_gen,push_gen,push_gen,h];rfl

def slot (F : Type) [Field F] (b z : I) :=
  (kick z (-coord F z)).comp (kick b (coord F z - coord F b))

theorem slot_at (h : b ≠ z) : slot F b z (axis F z) = axis F b := by
  simp [slot,kick_apply,coord,axis,h,Ne.symm h]

theorem slot_clear (h : b ≠ z) : slot F b z (axis F b) = 0 := by
  simp [slot,kick_apply,coord,axis,Ne.symm h]

theorem slot_off (h : b ≠ i) (e : z ≠ i) :
    slot F b z (axis F i) = axis F i := by
  simp [slot,kick_apply,coord,axis,h,e]

theorem slot_push (h : b ≠ z) (u : cut (coord F z) x = 0) :
    push (slot F b z) x = x - basisElt F b * cut (coord F b) x := by
  rw [slot,push_comp,kick_action,kick_action,map_sub,LinearMap.sub_apply,u,zero_sub,
    mul_neg,← sub_eq_add_neg,map_neg,LinearMap.neg_apply,map_sub,u,basisElt,cut_gen,
    show coord F z (axis F b) = 0 from by simp [coord,axis,Ne.symm h],
    zero_smul,cut_swap (coord F z) (coord F b),u]
  simp

theorem slot_cut (h : b ≠ z) (u : cut (coord F z) x = 0) :
    push (slot F b z) (cut (coord F b) x) = cut (coord F b) x := by
  have v : cut (coord F z) (cut (coord F b) x) = 0 := by
    rw [cut_swap,u,map_zero,neg_zero]
  rw [slot_push h v,CliffordAlgebra.contractLeft_contractLeft,mul_zero,sub_zero]

/-! D.4. Insertion is exact even when mandatory axes precede the new one. Their order need not have even length. -/
def inserted (b z : I) (A : Form F (I → F)) :=
  (arc z (coord F b)).plus (A.pull (slot F b z))

theorem slot_action (h : b ≠ z) (u : cut (coord F z) x = 0) :
    push (slot F b z) ((arc z (coord F b)).C (basisElt F z * x)) = flip F b x := by
  rw [arc_action,basisElt,cut_gen,show coord F z (axis F z) = 1 from by simp [coord,axis],
    one_smul,u,mul_zero,sub_zero,map_add,map_mul,push_gen,slot_at h,slot_cut h u,
    slot_push h u,flip_apply,basisElt,mul_sub,← mul_assoc (gen F (axis F b)),
    gen_self,zero_mul,sub_zero]

theorem slot_prefix (h : b ≠ z) (u : cut (coord F z) x = 0)
    (m : ∀ i ∈ W, b ≠ i ∧ z ≠ i) :
    push (slot F b z) ((arc z (coord F b)).C (term F W * (basisElt F z * x))) =
      term F W * flip F b x := by
  induction W with
  | nil =>
    change push (slot F b z) ((arc z (coord F b)).C ((1:D) * _)) = (1:D) * _
    rw [one_mul,one_mul];exact slot_action h u
  | cons i W ih =>
    obtain ⟨e,t⟩ := m i (List.mem_cons_self ..)
    have d : (arc z (coord F b)).val (axis F i) = 0 := by
      rw [arc_val];simp [coord,axis,e,t]
    have a := ih (fun j g => m j (List.mem_cons_of_mem _ g))
    change push (slot F b z) ((arc z (coord F b)).C (gen F (axis F i)*term F W * _)) =
      gen F (axis F i) * term F W * _
    rw [mul_assoc,mul_assoc,Form.expand,d,map_zero,LinearMap.zero_apply,
      add_zero,map_mul,push_gen,slot_off e t,a]

def marked (A : Form F (I → F)) (W : List I) (x : D) := A.C (term F W * x)

theorem slot_marked (A : Form F (I → F)) (h : b ≠ z) (u : cut (coord F z) x = 0)
    (m : ∀ i ∈ W, b ≠ i ∧ z ≠ i) :
    push (slot F b z) (marked (inserted b z A) (W++[z]) x) = marked A W (flip F b x) := by
  have t : term F (W++[z]) = term F W * basisElt F z := by
    rw [show term F (W++[z]) = term F W * term F [z] from word_append _ _ _]
    change _ * (basisElt F z * 1) = _
    rw [mul_one]
  rw [marked,marked,t,mul_assoc,inserted,Form.combine,← Form.natural,slot_prefix h u m]

/-! D.4. Pulling a linear map or adding a contact below a marked word. The same formulas apply to a test against any external column. -/
theorem marked_contact (A : Form F (I → F)) (x : D)
    (m : ∀ i ∈ W, Z.val (axis F i) = 0) :
    marked (Z.plus A) W x = marked A W (Z.C x) := by
  have r : Z.C (term F W * x) = term F W * Z.C x := by
    induction W with
    | nil => change Z.C (1*x) = 1*Z.C x;rw [one_mul,one_mul]
    | cons i W ih =>
      change Z.C (gen F (axis F i) * term F W * x) = gen F (axis F i) * term F W * Z.C x
      rw [mul_assoc,mul_assoc (gen F (axis F i)),Form.expand,m i (List.mem_cons_self ..),
        map_zero,LinearMap.zero_apply,add_zero,ih (fun j h => m j (List.mem_cons_of_mem _ h))]
  rw [marked,marked,Form.combine,r]

theorem marked_change (A : Form F (I → F)) (x : D)
    (m : ∀ i ∈ W, P₀ (axis F i) = axis F i) :
    push P₀ (marked (A.pull P₀) W x) = marked A W (push P₀ x) := by
  have r : push P₀ (term F W) = term F W := by
    induction W with
    | nil => exact map_one _
    | cons i W ih =>
      change push P₀ (gen F (axis F i) * term F W) = gen F (axis F i) * term F W
      rw [map_mul,push_gen,m i (List.mem_cons_self ..),ih (fun j h => m j (List.mem_cons_of_mem _ h))]
  rw [marked,marked,← Form.natural,map_mul,r]

/-! D.4. Mark the two flips of an entire deferred matrix. At the level of the linear test map, each insertion transfers the old component to a fresh slot and clears the old component. -/
section
variable {T : Set I}

/-- The first mark is for the current pivot. The second is for the initial
pivot, even if their indices coincide. -/
def bothForm (a b z z' : I) (M : Iso) (Z A : Form F (I → F)) :=
  inserted a z' ((Z.plus (inserted b z A)).pull M.toLinearMap)

/-! D.4. The entrance maps of the real descendants are composed in one final congruence and one addition of their contact matrix. -/
def includeOld (B : Op) (A : Form F (I → F)) := (form B).plus (A.pull (mat B))

theorem old_axis (r : Confined B L) (u : i ∉ L) : mat B (axis F i) = axis F i := by
  have a : B (gen F (axis F i)) = gen F (axis F i) := by
    have g := r.remote i u 1
    rw [mul_one,r.one,mul_one] at g
    exact g
  change (vac (B 1))⁻¹ • firstVec (B (gen F (axis F i))) = _
  rw [a,first_atom,r.one,map_one,inv_one,one_smul]

def fullForm (a b z z' : I) (M : Iso) (Z A : Form F (I → F)) (B : Op) :=
  includeOld B (bothForm a b z z' M Z A)

end

/-! D.4 and D.6. A word of untouched mandatory slots is a sequence of toggles on the left. Joining it to the physical reversal fixes the sign at every real axis. -/
section
variable {S : Set I} {K : Form F (I → F)}

theorem toggle_missing (n : W.Nodup) (u : ∀ i ∈ W, i ∉ S) (m : OnAxes S x) :
    toggle F W x = term F W * x := by
  induction W with
  | nil => exact (one_mul _).symm
  | cons i W ih =>
    obtain ⟨a,e⟩ := List.nodup_cons.mp n
    have r : OnAxes ({i} : Set I)ᶜ (term F W * x) := by
      refine (term_in ?_).product (m.more ?_)
      · intro j h;exact fun v => a ((Set.mem_singleton_iff.mp v) ▸ h)
      · intro j h;exact fun v => u i (List.mem_cons_self ..) ((Set.mem_singleton_iff.mp v) ▸ h)
    rw [toggle_cons,ih e (fun j h => u j (List.mem_cons_of_mem _ h)),flip_apply,
      cut_miss r (show i ∉ ({i} : Set I)ᶜ by simp),add_zero]
    exact (mul_assoc _ _ _).symm

theorem marking (n : W.Nodup) (u : ∀ i ∈ W, i ∉ S)
    (g : ∀ i ∈ X, i ∈ S) (m : OnAxes S x) :
    (toggle F (X++W.reverse)).symm x = term F W * ((toggle F X).symm x) := by
  rw [inverse,List.reverse_append,List.reverse_reverse,append,← inverse]
  exact toggle_missing n u ((WithinAxes.turning g).back (Set.Subset.refl _) m)

end

end

end NR53.Wedge.Spin.Deferred
