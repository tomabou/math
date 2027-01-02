import NR53.TieLabOldScene

/-! The empty postorder exchange induces a computed linear transfer on exposed columns. The dual of its primal matrix is exactly what a subsequent local call needs. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Retie
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}
open Old
variable {B E A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {A H : Form F (Fin n → F)} {T₁ : FamilyOut F (Fin n)} {q : Fin n → ℤ}
  {Z : List (Fin n)} {ρ : Wedge.Spin.Session F (Fin n)}

def dual (M : (Fin n → F) →ₗ[F] (Fin n → F)) := (LinearMap.toMatrix' M)ᵀ

theorem dual_coefficient (M : (Fin n → F) →ₗ[F] (Fin n → F)) (i j) :
    dual M i j = M (axis F i) j := rfl

theorem dual_apply (M : (Fin n → F) →ₗ[F] (Fin n → F)) (v : Fin n → F) :
    (dual M)ᵀ *ᵥ v = M v := by
  rw [dual,Matrix.transpose_transpose,LinearMap.toMatrix'_mulVec]

theorem dual_unit (h : Function.Injective M) : IsUnit (dual M) := by
  have m : IsUnit (dual M)ᵀ := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro x y e
    rw [dual_apply,dual_apply] at e
    exact h e
  rwa [Matrix.isUnit_iff_isUnit_det,Matrix.det_transpose,← Matrix.isUnit_iff_isUnit_det] at m

structure Between (color : Fin n → Bool) (p q : Fin n → ℤ)
    (W N : (Fin n → F) →ₗ[F] (Fin n → F)) (D : Matrix (Fin n) (Fin n) F) : Prop where
  unit : IsUnit D
  pull : Pulls D N W
  keep : Carries p q D
  shade : Preserves D color color

theorem stage_apply (f : Link Set.univ A₀ A₁ B [] Z) (A : Form F (Fin n → F))
    (y : Ext F (Fin n → F)) :
    rootStage A B Z [] (A₁ y) = A.C (A₀ y) := by
  rw [rootStage,List.append_nil]
  exact congrArg A.C (f.equation y).symm

theorem give (v : Built r β π p (Branched.signs color) T A₀) (full : β.zone = Set.univ)
    (f : Shifted β π p (Branched.signs color) T A₀ 0 0 1 [] q T₁ A₁ B E Z)
    (h : Legal p (Branched.signs color) A) :
    Between color p q (mat A₀) (mat A₁) (dual (mat (rootStage A B Z []))) := by
  let R := rootStage A B Z []
  have c : Link Set.univ A₀ A₁ B [] Z := full ▸ f.link
  have d : R 1 = 1 := by
    have z := stage_apply c A 1
    rw [f.build.confined.one,v.confined.one,Form.one] at z
    exact z
  have u := rootStage_spin A f.step.spin Z []
  have k : Pulls (dual (mat R)) (mat A₁) (mat A₀) := by
    intro x
    rw [dual_apply]
    have t := stage_apply c A (gen F x)
    rw [f.build.axis,v.axis,Form.atom] at t
    change (vac (R 1))⁻¹ • firstVec (R (gen F (mat A₁ x))) = _
    rw [d,map_one,inv_one,one_smul,show R (gen F (mat A₁ x)) = _ from t,first_atom]
  have a := f.root_filter h (List.nodup_nil (α:=Fin n)) (by simp)
    (by simp [weight]) (by simp [weight])
  rw [List.append_nil,twist_nil,twist_nil] at a
  refine ⟨dual_unit (mat_bij u (vac_ne d)).1,k,?_,?_⟩
  · intro i j x
    rw [dual_coefficient] at x
    exact (a.transfer i j x).1
  intro i j x
  rw [dual_coefficient] at x
  have w := (a.transfer i j x).2
  cases b : color i <;> cases t : color j <;> simp [Branched.signs,b,t] at w ⊢

/-! After redistributing any newly internal entries, the same output slots give a clean dictionary with the same transfer. -/
theorem tidy (u : Taped (WrittenAt ρ) true 0 β π p σ T A₀)
    (odd : ∀ i, σ i % 2 = 1) (same : β.uniform σ) (l : Legal p σ H) :
    ∃ T₁ A₁, Kept (WrittenAt ρ) true 0 β π p σ T₁ A₁ ∧
      mat A₁ = mat A₀ ∧ forestForm (outerBlock β H) A₁ = forestForm H A₀ := by
  obtain ⟨Q,C₀,h,v⟩ := u.save odd same (inner_legal β l)
  have e (x) : (outerBlock β H).C (C₀ x) = H.C (A₀ x) := by
    rw [v,← Form.combine,partition_block]
  refine ⟨Q,C₀,h,?_,?_⟩
  · apply LinearMap.ext
    intro y
    have z := v (gen F y)
    rw [h.clean.built.axis,u.built.axis,Form.atom] at z
    simpa only [first_atom] using congrArg firstVec z
  apply Contacts.vac_unique
  intro x
  rw [← forestForm_vac _ h.clean.built.operator h.clean.built.confined.one,
    ← forestForm_vac _ u.built.operator u.built.confined.one,e]

theorem blank_pick (β : Spin.Structure (Fin n)) : Pick β [] := by
  induction β with
  | void => exact .void
  | pair => exact .empty
  | merge _ _ a b => exact .both a b
  | stretchBy _ _ a => exact .high a

theorem sign_odd (color : Fin n → Bool) (i : Fin n) : Branched.signs color i % 2 = 1 := by
  cases h : color i <;> simp [Branched.signs,h]

theorem same_raw (u : Built r β π p σ T A₀)
    (e : Exchange β π p σ T A₀ A 0 0 1 [] [] q T₁ A₁ H) :
    forestForm H A₁ = forestForm A A₀ := by
  apply Contacts.vac_unique
  intro x
  have g := e.value x
  have v := e.built
  rw [← forestForm_vac _ v.operator v.confined.one,
    ← forestForm_vac _ u.operator u.confined.one]
  change vac (A.C (A₀ x)) = vac (H.C (A₁ x)) * vac (A.C (1 * 1)) at g
  rwa [one_mul,Form.one,map_one,mul_one,eq_comm] at g

theorem move (z : Taped (ReadyAt ρ ∅) r 0 β π p (Branched.signs color) T A₀)
    (full : β.zone = Set.univ) (init : ρ.Start ∅ 0 β.zone π)
    (l : Legal p (Branched.signs color) A) :
    ∃ q T₁ A₁ H D, Between color p q (mat A₀) (mat A₁) D ∧
      Legal q (Branched.signs color) H ∧
      Taped (WrittenAt ρ) true 0 β π q (Branched.signs color) T₁ A₁ ∧
      forestForm H A₁ = forestForm A A₀ ∧
      ∀ i ∈ β.zone, ρ.charge β.nodes i = q i := by
  have nd : ([] : List (Fin n)).Nodup := List.nodup_nil
  have x : (1 : Ext F (Fin n → F)) = A₀ (Wedge.term F ([] : List (Fin n)).reverse) :=
    z.built.confined.one.symm
  obtain ⟨_,f⟩ := (z.built.reads 0 0 1).mpr ⟨[],blank_pick β,by simp [weight],by simp [weight],x⟩
  have v : vac (A.C (Wedge.term F ([] : List (Fin n)).reverse * 1)) ≠ 0 := by
    change vac (A.C (1*1)) ≠ 0
    rw [one_mul,Form.one,map_one]
    exact one_ne_zero
  obtain ⟨Z,q,T₁,A₁,H,e,d,b,_⟩ :=
    z.exchange (sign_odd _) l nd (by simp) f (by simp [weight]) v
      ⟨[],nd,fun i => by simp,x⟩ init
  obtain ⟨B,E,W,g,_⟩ := e.shifted
  have y : Z = [] := List.Perm.eq_nil (g.selected nd x)
  subst Z
  have h := e.legal
  rw [List.append_nil,twist_nil,twist_nil] at h
  rw [List.append_nil,twist_nil,twist_nil,twist_nil] at d
  exact ⟨_,_,_,_,_,give z.built full g l,h,d,same_raw z.built e,b.prices⟩

/-! An empty exchange reads only the postorder packet and the leaf charges. It has no active rows of the raw contact matrix. -/
def job (n : ℕ) (κ : Replace.Packet F) (fees : Mem ℤ) : Postorder.Job F :=
  (boundPacket n κ,fees,fun _ => false,fun _ _ => 0)

def next (n : ℕ) (κ : Replace.Packet F) (fees : Mem ℤ) := (job n κ fees).refreshed

def price (n : ℕ) (κ : Replace.Packet F) (fees : Mem ℤ) (i : Fin n) :=
  (job n κ fees).output.2.1 i.val

theorem replay (h : Kept (orderTag n κ).Known r 0 β π p (Branched.signs color) T A₀)
    (size : κ.1 = β.nodes) (cost : ∀ i, π i = fees i.val) (full : β.zone = Set.univ)
    (same : β.uniform (Branched.signs color))
    (legal : Legal p (Branched.signs color) A) (blank : Blank β A) :
    ∃ Q B H D, Between color p (price n κ fees) (mat A₀) (mat B) D ∧
      Kept (orderTag n (next n κ fees)).Known true 0 β π (price n κ fees)
        (Branched.signs color) Q B ∧
      Legal (price n κ fees) (Branched.signs color) H ∧ Blank β H ∧
      forestForm H B = forestForm A A₀ ∧
      Restitch.Played (orderTag n (next n κ fees)) β.zone π := by
  let z := job n κ fees
  let e : Fin n ≃ Fin z.width := Equiv.refl _
  have b : Postorder.Readable z e π ∅ (forestForm A A₀) :=
    ⟨fun i => (cost i).symm,fun _ => iff_of_false Bool.false_ne_true id,fun _ u => u.elim⟩
  have c : (z.archive e).Span 0 z.count β.zone := by
    have g := h.taped.span
    rw [zero_add,← size] at g
    exact g
  have d : z.shape.Sound := Postorder.sound c
  have f := h.prepare blank (b.feed d)
  obtain ⟨q,Q,B,H,D,y,l,t,m,v⟩ := move f full (b.initial β.zone) legal
  have a : price n κ fees = q := by
    funext i
    change z.output.2.1 (e i).val = _
    rw [Postorder.Job.final_charge,show z.count = β.nodes from size]
    exact v i (by rw [full];exact Set.mem_univ _)
  obtain ⟨Q',A',g,u,w⟩ := tidy t (sign_odd _) same l
  rw [a]
  refine ⟨Q',A',outerBlock β H,D,?_,Postorder.Job.again g,outer_legal _ l,
    out_zero _ _,w.trans m,?_⟩
  · rw [u];exact y
  apply Restitch.played g size
  intro i x
  exact (b.initial β.zone i x).trans (ite_eq_right id)

end NR53.Repair.Actual.Retie
