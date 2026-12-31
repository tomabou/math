import NR53.RestartAligned

/-! An embedding of the new axes only needs to preserve the two ends of every real pair and the remaining unit columns. These identities determine all future pivot domains. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) m}
  {a : Layout p S n} {e : Fin m ↪ Fin n} {V : Selection p}
  {i j k : Fin n} {x : Shrink F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l : Ordinary.Answer} {v : Addr}
variable {side₀ : Fin n → Bool} {γ : Spin.Structure (Fin m)}
  {y : Package F} {M : Form F (Fin m → F)} {A₂ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {P₂ : FamilyOut F (Fin m)} {c : Mem F} {root : Mem ℕ}
open Spin.Crop

section

structure Maps (τ : Reprice.Task (Ordinary.Name p S) m) (a : Layout p S n)
    (e : Fin m ↪ Fin n) : Prop where
  pair : ∀ i, e ((layout τ).leg i) = a.leg i
  unit : ∀ j, e ((layout τ).unit j) = a.unit j

namespace Maps
variable (b : Maps τ a e)
include b

theorem real : e ⁻¹' Set.range a.leg = realm τ := by
  ext i
  exact ⟨fun ⟨j,u⟩ => ⟨j,e.injective ((b.pair j).trans u)⟩,
    by rintro ⟨j,rfl⟩; exact ⟨j,(b.pair j).symm⟩⟩

theorem includes (s : Aligned a α) : α.zone ⊆ Set.range e := by
  rw [s.zone]
  rintro _ ⟨j,rfl⟩
  exact ⟨_,b.pair j⟩

theorem zone (f : Frame e α γ) (s : Aligned a α) : γ.zone = realm τ := by
  rw [← f.zone,s.zone,b.real]

theorem domains (V : Selection p) (T : Selection r) :
    Set.range (fun i : ↥((layout τ).domain V T) => e i.val) = a.domain V T := by
  ext i
  constructor
  · rintro ⟨⟨j,y⟩,rfl⟩
    change j ∈ (layout τ).order V ++ (layout τ).cuts T at y
    change e j ∈ a.order V ++ a.cuts T
    rw [List.mem_append,(layout τ).real,(layout τ).single] at y
    rw [List.mem_append,a.real,a.single]
    rcases y with ⟨k,h,d,rfl⟩|⟨k,h,rfl⟩
    · exact .inl ⟨_,h,d,b.pair _⟩
    · exact .inr ⟨_,h,(b.unit k).symm⟩
  · intro y
    change i ∈ a.order V ++ a.cuts T at y
    rw [List.mem_append,a.real,a.single] at y
    rcases y with ⟨k,h,d,rfl⟩|⟨k,h,rfl⟩
    · exact ⟨⟨_,List.mem_append_left _ ((layout τ).real.mpr ⟨k,h,d,rfl⟩)⟩,b.pair _⟩
    · exact ⟨⟨_,List.mem_append_right _ ((layout τ).single.mpr ⟨k,h,rfl⟩)⟩,b.unit _⟩

theorem basis (s : BaseForm A J S a C) : BaseForm A J S (layout τ) (C.submatrix e e) := by
  refine ⟨s.basis,s.alt.pull _,?_⟩
  intro V T h
  rw [← s.test _ _ h,← b.domains]
  let g := fun i : ↥((layout τ).domain V T) => i.val
  have u : Function.Injective g := Subtype.val_injective
  have y : Set.range g = (layout τ).domain V T := by ext; simp [g]
  have r := range_regular (C.submatrix e e) g
  have l := range_regular C (e ∘ g)
  rw [and_iff_right u,y] at r
  rw [and_iff_right (e.injective.comp u)] at l
  exact r.symm.trans l

theorem prices (z : Rates a J w L π) : Rates (layout τ) J w L (π ∘ e) := by
  constructor
  · intro i
    simp only [Function.comp_apply,b.pair,z.pair]
  intro j
  simp only [Function.comp_apply,b.unit,z.solo]

theorem twin (h : Twin a s) : Twin (layout τ) (s ∘ e) := by
  intro i
  simp only [Function.comp_apply,b.pair,h i]

end Maps

end

/-! Separating tests for all singleton pair masks determine the two names under each leaf. The normalized label is always the second endpoint. -/
def tandem (a : Layout p S n) (j i : Fin n) :=
  ∃ k, j = a.leg (k,true) ∧ i = a.leg (k,false)

theorem first_pair (u : Aligned a α) (d : Spin.Built true α π q s P₀ A₀) :
    α.Pairs (fun j i => tandem a j i ∨ tandem a i j) := by
  apply Spin.Structure.pairs_of_closed _ a.order u.closed _ d
  intro i h k _ ne e
  rw [u.zone] at h
  obtain ⟨⟨j,c⟩,rfl⟩ := h
  have z := (e {j}).mp (a.real.mpr ⟨j,mem_singleton_self j,c,rfl⟩)
  obtain ⟨b,g,t,rfl⟩ := a.real.mp z
  have y := mem_singleton.mp g
  subst b
  cases c <;> cases t
  · exact (ne rfl).elim
  · exact .inr ⟨j,rfl,rfl⟩
  · exact .inl ⟨j,rfl,rfl⟩
  · exact (ne rfl).elim

theorem Maps.lift {i j : Fin m} (b : Maps τ a e) (c : tandem a (e i) (e j)) :
    realPair τ i j := by
  obtain ⟨k,v,y⟩ := c
  exact ⟨k,e.injective (v.trans (b.pair _).symm),e.injective (y.trans (b.pair _).symm)⟩

theorem Maps.ends (b : Maps τ a e) (u : Aligned a α)
    (d : Spin.Built true α π q s P₀ A₀) (v : Frame e α γ) :
    γ.Pairs (fun i j => realPair τ i j ∨ realPair τ j i) :=
  v.pairs (first_pair u d) (fun _ _ h => h.imp b.lift b.lift)

theorem ztones (g : Assign x.1 e side₀) : signs side₀ ∘ e = tones m x.rows := by
  change signs (side₀ ∘ e) = _
  rw [g.rows_first]
  rfl

theorem same_rate (u : Assign x.1 e side₀) (b : Maps τ a e)
    (z : Rates a J w L (leafFees n x.2.1)) :
    Rates (layout τ) J w L (leafFees m x.table) := by
  rw [u.fees]
  exact b.prices z

end NR53.Branched.Restart
