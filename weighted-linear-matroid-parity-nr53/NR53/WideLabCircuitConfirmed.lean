import NR53.WideLabCircuitInsertTime

/-! Matrix identities for the two kinds of simultaneous updates. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Circuit
open Matrix Finset Module Skew Crop
open scoped Classical
variable {F I J : Type} [Field F]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
local notation "V" => I → F
local notation "D" => Ext F (I → F)
local notation "E" => Ext F (J → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
variable {e : I ↪ J} {z z' y : J} {W : List J}
  {L S : Set I} {a b i j : I} {X : List I}
  {A H Z : Form F (I → F)} {K : Form F (J → F)}
  {P : (J → F) →ₗ[F] (I → F)} {B C G : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {M : (I → F) ≃ₗ[F] (I → F)} {f : (I → F) →ₗ[F] (I → F)}
  {p s : I → ℤ}
variable {V₀ : Type} {g h : V₀} {l : List V₀}
variable {O T U : Set J} {Q R N : Part F J} {pieces edits : V₀ → Part F J}
  {groups : V₀ → Set J}
variable {old new : V₀ → J} {drop : J → Bool} {source : J → J}
  {side : J → Bool} {s₀ : Set V₀}

theorem Part.transport (v : ∀ g, (pieces g).contact.val = 0) (l : List V₀) :
    (Part.series pieces l).contact.val = 0 := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change (pieces g).contact.val x y + (Part.series pieces l).contact.val
      ((pieces g).transfer x) ((pieces g).transfer y) = 0
    rw [v,ih]
    simp

theorem Part.passive (v : ∀ g, (pieces g).transfer = LinearMap.id) (l : List V₀) :
    (Part.series pieces l).transfer = LinearMap.id := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    change (Part.series pieces l).transfer.comp (pieces g).transfer = _
    rw [v,ih];rfl

theorem Part.entry (Q : Part F J) (K : Form F (J → F)) (i j : J) :
    physical (Q.add K) i j = physical Q.contact i j +
      Q.transfer (axis F i) ⬝ᵥ physical K *ᵥ Q.transfer (axis F j) := by
  change Q.contact.val (axis F i) (axis F j) + K.val (Q.transfer (axis F i)) (Q.transfer (axis F j)) = _
  rw [Contacts.coordinates K]
  rfl

theorem Part.relabel (t : Q.contact.val = 0) (K : Form F (J → F)) (i j : J) :
    physical (Q.add K) i j =
      Q.transfer (axis F i) ⬝ᵥ physical K *ᵥ Q.transfer (axis F j) := by
  rw [Q.entry,show physical Q.contact i j = 0 from by
    change Q.contact.val (axis F i) (axis F j) = 0; rw [t];rfl,zero_add]

theorem Part.pass (t : Q.transfer = LinearMap.id) (K : Form F (J → F)) (i j : J) :
    physical (Q.add K) i j = physical Q.contact i j + physical K i j := by
  change Q.contact.val (axis F i) (axis F j) + K.val (Q.transfer (axis F i)) (Q.transfer (axis F j)) = _
  rw [t]
  rfl

/-! A color-preserving transformation and a bipartite contact preserve the two-sided storage invariant. -/
structure Preserves (Q : Part F J) (side : J → Bool) : Prop where
  mask : Graded (physical Q.contact) side Bool.not
  rows : ∀ i j, Q.transfer (axis F i) j ≠ 0 → side i = side j

theorem Preserves.add (p : Preserves Q side) (q : Graded (physical K) side Bool.not) :
    Graded (physical (Q.add K)) side Bool.not := by
  intro i j d
  by_contra u
  apply d
  rw [Q.entry,not_ne_iff.mp (mt (p.mask i j) u),zero_add]
  unfold dotProduct
  apply sum_eq_zero
  intro h _
  by_cases m : Q.transfer (axis F i) h = 0
  · rw [m,zero_mul]
  apply mul_eq_zero.mpr
  right
  change (∑ y, physical K h y * Q.transfer (axis F j) y) = 0
  apply sum_eq_zero
  intro k _
  by_cases t : Q.transfer (axis F j) k = 0
  · rw [t,mul_zero]
  have b : physical K h k = 0 :=
    not_ne_iff.mp (mt (q h k) (by rwa [← p.rows _ _ m,← p.rows _ _ t]))
  rw [b,zero_mul]

/-! Side preservation is stable under extension by the mandatory axes and under disjoint products. -/
theorem Preserves.series
    (m : ∀ g, Quiet (groups g) (pieces g))
    (d : ∀ i j, i ≠ j → Disjoint (groups i) (groups j))
    (n : l.Nodup) (v : ∀ g, Preserves (pieces g) side) :
    Preserves (Part.series pieces l) side := by
  constructor
  · intro i j z
    change (Part.series pieces l).contact.val (axis F i) (axis F j) ≠ 0 at z
    by_cases w : ∃ g ∈ l, i ∈ groups g
    · obtain ⟨g,u,q⟩ := w
      rw [(Quiet.active m d n u q).2] at z
      exact (v g).mask _ _ z
    push Not at w
    exact (z (by rw [(Quiet.idle_axis m w).2,LinearMap.zero_apply])).elim
  intro i j z
  by_cases w : ∃ g ∈ l, i ∈ groups g
  · obtain ⟨g,u,q⟩ := w
    rw [(Quiet.active m d n u q).1] at z
    exact (v g).rows i j z
  push Not at w
  rw [(Quiet.idle_axis m w).1] at z
  have k : j = i := by by_contra p; simp [axis,p] at z
  rw [k]

theorem Preserves.direct
    (v : ∀ i j, f (axis F i) j ≠ 0 → side (e i) = side (e j))
    (m : Graded (physical A) (side ∘ e) Bool.not) :
    Preserves (Circuit.direct e f A) side := by
  constructor
  · intro i j z
    change A.val (Crop.take F e (axis F i)) (Crop.take F e (axis F j)) ≠ 0 at z
    by_cases p : i ∈ Set.range e
    case neg => exact (z (by rw [take_out p,map_zero,LinearMap.zero_apply])).elim
    by_cases t : j ∈ Set.range e
    case neg => exact (z (by rw [take_out t,map_zero])).elim
    obtain ⟨i,rfl⟩ := p
    obtain ⟨j,rfl⟩ := t
    rw [take_axis,take_axis] at z
    exact m i j z
  intro i j z
  change extend e f (axis F i) j ≠ 0 at z
  by_cases p : i ∈ Set.range e
  case neg =>
    rw [extend_out p] at z
    have k : j = i := by by_contra d; simp [axis,d] at z
    rw [k]
  obtain ⟨i,rfl⟩ := p
  rw [← incl_axis,extend_on] at z
  by_cases t : j ∈ Set.range e
  case neg => exact (z (incl_zero t _)).elim
  obtain ⟨j,rfl⟩ := t
  apply v
  rwa [show incl F e (f (axis F i)) (e j) = f (axis F i) j from
    congrFun (take_incl e _) j] at z

end NR53.Wedge.Spin.Deferred.Circuit
