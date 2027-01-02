import NR53.ReachClean
import NR53.RouteKnown
import NR53.ReachMatrix
import NR53.RouteInside

/-! P.7 with arbitrary proofs of the recorded column values that are independent of the exterior operator. This specializes to the physical postorder format. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Remedy
open Matrix Finset Module Skew
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "P" => (I → F) × Dual F (I → F)
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
variable {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable [DecidableEq I] {p s q t u d : I → ℤ} {w b : ℤ} {x y : Ext F (I → F)}
  {i j k a : I} {l : ℤ} {X Y : List I} {v : I → F}
  {T U : Ext F (I → F) →ₗ[F] Ext F (I → F)}
  {A : Form F (I → F)} {L : Set I}
variable [Fintype I] {M N : Submodule F (Ext F (I → F))}
  {G R : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable {p' s' q' t' : I → ℤ}
variable {J : Set I}
variable {b' w' : ℤ}
variable {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Z Z' : List I}
variable {h : v j = 1} {δ : I → F} {P₀ Q₀ P₁ : FamilyOut F I}
  {D₀ D₁ : Set (Ext F (I → F))}
variable {Q₁ : FamilyOut F I} {π π' : I → ℤ}
  {z z' : Ext F (I → F)}
variable {α β : Structure I} {r : Bool}
variable {W : List I} {K H : Form F (I → F)}
variable {C Z₀ Z₁ : Form F (I → F)} {ρ : I → I → Prop}
variable {f : Dual F (I → F)} {M₀ M₁ : (I → F) ≃ₗ[F] (I → F)}
open Replace.Adaptive
variable [DecidableEq F] {o o' : ℕ} {Δ : Set I}
open scoped Classical
variable {check : Check F I}

def Recorded (check : Check F I) (o : ℕ) (r : Bool) (α : Structure I) (π p s : I → ℤ) (A₀ : Op) (K : Form F V) :=
  ∃ Q B, Kept check r o α π p s Q B ∧ ∀ z, B z = (innerBlock α K).C (A₀ z)

theorem Recorded.merge (a : Recorded check o r α π p s A₀ K) (b : Recorded check (o+α.nodes) r β π p s C₀ K)
    (d : Disjoint α.zone β.zone) : Recorded check o r (.merge α β) π p s (A₀.trans C₀) K := by
  obtain ⟨_,A₁,g,h⟩ := a
  obtain ⟨_,C₁,u,v⟩ := b
  refine ⟨_,_,.merge g u d,?_⟩
  intro z
  rw [inner_join d,Form.combine,LinearEquiv.trans_apply,LinearEquiv.trans_apply,h]
  have y : WithinAxes (pairing (innerBlock α K)) α.zone := by
    intro S e x m
    exact m.contract _
  have c := u.clean.built.confined.commute d.symm y (inner_remote _ _) (A₀ z)
  rw [pairing_apply,pairing_apply,v] at c
  rw [← c,← Form.combine,← Form.combine]
  congr 2
  apply form_ext
  intro i j
  exact add_comm _ _

theorem record_empty (K : Form F V) (r : Bool) (π p s : I → ℤ) :
    Recorded check o r .void π p s (LinearEquiv.refl F D) K := by
  have a : innerBlock .void K = Contacts.emptyForm := by
    apply form_ext
    intro i j
    rw [inner_at,ite_eq_right (by simp [Structure.together])]
    rfl
  refine ⟨_,_,.void,?_⟩
  intro x
  rw [a,Contacts.empty]

theorem record_pair (m : Legal p s (innerBlock (.pair j i) K)) (odd : ∀ i, s i % 2 = 1)
    (n : i ≠ j) (y : ∀ k ∈ ({j,i} : Set I), π k = p k) (a : s j = s i) :
    Recorded check o r (.pair j i) π p s (LinearEquiv.refl F D) K := by
  have t (k) (u : k ∈ ({j,i} : Set I)) : s k = s i := by
    simp at u
    rcases u with rfl | rfl
    · exact a
    · rfl
  have h : innerBlock (.pair j i) K = Contacts.emptyForm := by
    apply form_ext
    intro k l
    change _ = 0
    by_contra d
    have e := (m _ _ d).2
    rw [inner_at] at d
    split at d
    next v =>
      obtain ⟨c,b⟩ := Structure.member v
      have := odd i
      rw [t _ c,t _ b] at e
      omega
    · contradiction
  refine ⟨_,_,.pair n y odd,?_⟩
  intro x
  rw [h,Contacts.empty]

def Stable (check : Check F I) :=
  ∀ {o L π p s l j v A B}, check o L π p s l j v A → check o L π p s l j v B

theorem known {a : Archive F I} : Stable a.Known := by
  intro o L π p s l j v A B e
  exact ⟨e.valid,e.area,e.time,e.base,e.pin,e.row⟩

set_option maxHeartbeats 1400000 in
theorem save (witness : Stable check) (c : Taped check r o α π p s P₀ A₀) (odd : ∀ i, s i % 2 = 1)
    (a : α.uniform s) (g : Legal p s (innerBlock α K)) : Recorded check o r α π p s A₀ K := by
  induction c generalizing K with
  | void => exact record_empty _ _ _ _ _
  | pair n v _ => exact record_pair g odd n v a
  | @merge idx α β _ _ _ _ _ _ _ _ _ d ih ik =>
    rw [Structure.uniform] at a
    exact (ih odd a.1 (inner_sub (α:=.merge α β) (fun _ _ h => Or.inl h) g)).merge
      (ik odd a.2 (inner_sub (α:=.merge α β) (fun _ _ h => Or.inr h) g)) d
  | @raise idx α π p s P₀ A₀ l j v h A d pos u y leg off small range valid entry ih =>
    let B := innerBlock (.stretchBy l α) K
    let U := A.plus (B.pull (rebase j v))
    have m : Legal p s U := leg.plus ((g.back pos.le).undo y)
    obtain ⟨Q,C₀,f,z⟩ := ih odd a (inner_legal _ m)
    have w : ∀ i ∉ α.zone, B.val (axis F i) = 0 := fun _ e => inner_out e
    have v₀ : ∀ i ∉ α.zone, U.val (axis F i) = 0 := give_back off w u small
    have e := cascade z
    have r₀ := same_valid d.built f.clean.built odd pos y (outer_legal _ m) g (valid _ pos) e
    refine ⟨_,_,.raise (h:=h) f pos u y (outer_legal _ m)
      (fun i v => outer_out (v₀ i v)) (out_zero _ _) small range r₀ (witness entry),e⟩
  | adjust _ z e ih =>
    obtain ⟨_,_,h,f⟩ := ih z (a.congr (fun i h => (e i h).2.2.symm))
      (inner_fine g (fun i h => ⟨(e i h).2.1.symm,(e i h).2.2.symm⟩))
    exact ⟨_,_,.adjust h z e,f⟩

/-! A price-feasible correction preserves all recorded pivot columns. Its contribution to the raw array is the pullback by the exact exposed-axis map. -/
theorem adjust (witness : Stable check) (c : Kept check r o α π p s P₀ A₀)
    (odd : ∀ i, s i % 2 = 1) (a : α.uniform s) (g : Legal p s K) :
    ∃ Q C₀, Kept check r o α π p s Q C₀ ∧ mat C₀ = mat A₀ ∧
      forestForm (outerBlock α K) C₀ = forestForm K A₀ := by
  obtain ⟨Q,C₀,h,v⟩ := save (check:=check) witness c.taped odd a (inner_legal α g)
  have e (x) : (outerBlock α K).C (C₀ x) = K.C (A₀ x) := by
    rw [v,← Form.combine,partition_block]
  refine ⟨Q,C₀,h,?_,?_⟩
  · apply LinearMap.ext; intro y
    have z := v (gen F y)
    rw [h.clean.built.axis,c.clean.built.axis,Form.atom] at z
    simpa only [first_atom] using congrArg firstVec z
  · apply Contacts.vac_unique
    intro x
    rw [← forestForm_vac _ h.clean.built.operator h.clean.built.confined.one,
      ← forestForm_vac _ c.clean.built.operator c.clean.built.confined.one,e]

theorem plus (c : Built r α π p s P₀ A₀) :
    forestForm (A.plus K) A₀ = (forestForm A A₀).plus (K.pull (mat A₀)) := by
  have u (H : Form F V) : pairing H 1 = 1 := H.one
  rw [forestForm,forestForm,unit_form c.operator c.confined.one (u A),
    unit_form c.operator c.confined.one (u (A.plus K)),form_pairing,form_pairing]
  apply form_ext; intro i j
  exact (add_assoc _ _ _).symm

end NR53.Wedge.Spin.Remedy
