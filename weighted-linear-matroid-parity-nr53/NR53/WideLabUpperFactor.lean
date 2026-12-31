import NR53.WideLabUpperReadScope
import NR53.WideLabCut
import NR53.ContactProduct

/-! D.2. Normalization keeps upper contacts only between different children, and every exposed cut remains an identity leaf. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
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
namespace Upper
variable {c d₀ : Upper I} {ρ ρ' φ φ' : I → I}
variable {W : List I} {H K : Form F (I → F)} {Δ : Set I}

inductive Clean (r : Bool) :
    Upper I → (I → I) → (I → ℤ) → (I → ℤ) → (I → ℤ) → FamilyOut F I → Op → Prop
  | real {α : Structure I} {ρ : I → I} {π p s : I → ℤ} {P₀ : FamilyOut F I} {A₀ : Op}
      (u : Spin.Clean r α π p s P₀ A₀) :
      Clean r (.real α) ρ π p s P₀ A₀
  | cut {α : Structure I} {ρ : I → I} {π p s : I → ℤ} {l : ℤ} {j : I}
      (pos : 0 < l) (pin : j ∈ α.zone) (names : ∀ i ∈ α.zone, ρ i = j)
      (v : ∀ i ∈ α.zone, π i = p i) (o : ∀ i, s i % 2 = 1) :
      Clean r (.cut l α) ρ π p s (leaf F p s j α.zone) (LinearEquiv.refl _ _)
  | merge {c d₀ : Upper I} {ρ : I → I} {π p s : I → ℤ} {P₀ P₁ : FamilyOut F I} {A₀ A₁ : Op}
      (u : Clean r c ρ π p s P₀ A₀) (v : Clean r d₀ ρ π p s P₁ A₁)
      (e : Disjoint c.zone d₀.zone) :
      Clean r (.merge c d₀) ρ π p s (combine P₀ P₁) (A₀.trans A₁)
  | raise {c : Upper I} {ρ : I → I} {π p s : I → ℤ} {P₀ : FamilyOut F I} {A₀ : Op}
      {l : ℤ} {j : I} {v : I → F} {h : v j = 1} {A : Form F (I → F)}
      (child : Clean r c ρ π p s P₀ A₀)
      (pos : 0 < l) (held : j ∈ c.zone) (allow : Allowed p s j v)
      (legal : Legal p s A) (off : ∀ i ∉ c.zone, A.val (axis F i) = 0)
      (cross : ∀ i k, c.full.together i k → A.val (axis F i) (axis F k) = 0)
      (small : ∀ i ∉ c.zone, v i = 0)
      (range : r = true → ∀ i, v i ≠ 0 → p i - p j < 2*l)
      (all : ∀ m : ℤ, 0 < m → Realizes (stretch p j m) s
        (installed P₀ p A j v) (stars F j c.zone)) :
      Clean r (.rise l c) ρ π (stretch p j l) s (installed P₀ p A j v)
        (A₀.trans (liftAt A j v h))
  | adjust {c : Upper I} {ρ ρ' : I → I} {π p s π' q t : I → ℤ} {P₀ : FamilyOut F I} {A₀ : Op}
      (old : Clean r c ρ π p s P₀ A₀) (odd : ∀ i, s i % 2 = 1)
      (eq : ∀ i ∈ c.zone, π i = π' i ∧ p i = q i ∧ s i = t i ∧ ρ i = ρ' i) :
      Clean r c ρ' π' q t P₀ A₀

theorem Clean.build (m : Clean r c ρ π p s P₀ A₀) : Build r c ρ π p s P₀ A₀ := by
  induction m with
  | real h => exact .real h.built
  | cut d e f g h => exact .cut d e f g h
  | merge _ _ e g k => exact .merge g k e
  | raise _ a d b u s _ v w z g => exact .raise g a d b u s v w z
  | adjust _ o d g => exact .adjust g o d

/-! D.2. The only removed entries are contacts internal to a virtual leaf, never a contact between distinct leaves. -/
theorem uniform.congr (h : c.uniform s) (e : ∀ i ∈ c.zone, s i = t i) : c.uniform t := by
  induction c with
  | real α => exact Structure.uniform.congr (α:=α) h e
  | cut => trivial
  | merge _ _ a b =>
    rw [uniform] at h ⊢
    exact ⟨a h.1 (fun i f => e i (.inl f)),b h.2 (fun i f => e i (.inr f))⟩
  | rise _ _ a => exact a h e

theorem uniform.turn (h : c.uniform s) (d : c.Changed ρ ρ' Z) : c.uniform (twist Z s) := by
  induction c with
  | real α => exact Structure.uniform.change (α:=α) h d
  | cut => trivial
  | merge _ _ a b =>
    rw [uniform] at h ⊢
    rw [Changed] at d
    exact ⟨a h.1 d.1,b h.2 d.2⟩
  | rise _ _ a => exact a h d

def internal : Upper I → I → I → Prop
  | .real _, _, _ => False
  | .cut _ α, i, j => i ∈ α.zone ∧ j ∈ α.zone
  | .merge c d, i, j => c.internal i j ∨ d.internal i j
  | .rise _ c, i, j => c.internal i j

theorem internal.members (e : c.internal i j) : i ∈ c.zone ∧ j ∈ c.zone := by
  induction c with
  | real => exact False.elim e
  | cut => exact e
  | merge _ _ a b =>
    rcases e with h|h
    · exact ⟨.inl (a h).1,.inl (a h).2⟩
    exact ⟨.inr (b h).1,.inr (b h).2⟩
  | rise _ _ a => exact a e

/-! D.2. Legal same-leaf correction forms commute with all operations on other blocks. -/
section
variable {J₀ J₁ C : Form F (I → F)} {R₀ R₁ : FamilyOut F I}

structure Residue (c : Upper I) (π s : I → ℤ) (H : Form F V) : Prop where
  legal : Legal π s H
  whereAt : ∀ i j, H.val (axis F i) (axis F j) ≠ 0 → c.internal i j

theorem Residue.zero (c : Upper I) (π s : I → ℤ) : Residue c π s (Contacts.emptyForm (F:=F) (I:=I)) :=
  ⟨fun _ _ h => False.elim (h rfl),fun _ _ h => False.elim (h rfl)⟩

theorem Residue.reassign (a : Residue c π s H)
    (e : ∀ i ∈ c.zone, π i = π' i ∧ s i = t i) : Residue c π' t H := by
  refine ⟨?_,a.whereAt⟩
  intro i j h
  obtain ⟨u,v⟩ := (a.whereAt i j h).members
  rw [← (e i u).1,← (e i u).2,← (e j v).1,← (e j v).2]
  exact a.legal _ _ h

theorem Residue.off (a : Residue c π s H) (u : i ∉ c.zone) : H.val (axis F i) = 0 := by
  apply row_zero
  intro j
  by_contra e
  exact u (a.whereAt _ _ e).members.1

theorem Residue.join (a : Residue c π s H) (g : Residue d₀ π s K) :
    Residue (.merge c d₀) π s (H.plus K) := by
  refine ⟨a.legal.plus g.legal,?_⟩
  intro i j t
  change H.val (axis F i) (axis F j) + K.val (axis F i) (axis F j) ≠ 0 at t
  by_cases v : H.val (axis F i) (axis F j) = 0
  · rw [v,zero_add] at t
    exact Or.inr (g.whereAt i j t)
  exact Or.inl (a.whereAt i j v)

/-! D.2. An internal correction is an isolated even operator with a scalar-preserving vacuum. -/
theorem Residue.confined (a : Residue c π s H) : Confined (pairing H) c.zone := by
  refine confine (fun _ _ _ h => h.contract H) ?_ H.one ?_
  · intro i h x
    rw [pairing_apply,pairing_apply,basisElt,H.expand,a.off h,map_zero,
      LinearMap.zero_apply,add_zero]
  intro x y m g
  have f : H.C y = y := by
    induction g with
    | unit => exact H.one
    | zero => exact map_zero _
    | add _ _ b c => rw [map_add,b,c]
    | scale r _ b => rw [map_smul,b]
    | left e _ b => rw [basisElt,H.expand,a.off e,map_zero,LinearMap.zero_apply,add_zero,b]
  have t : ∀ i ∈ c.zone, ∀ j ∈ c.zoneᶜ, H.val (axis F i) (axis F j) = 0 := by
    intro _ _ j h
    rw [H.skew,a.off h,LinearMap.zero_apply,neg_zero]
  change H.C (x*y) = H.C x*y
  rw [m.factor g t,f]

theorem Residue.rise (a : Residue c π s H) : Residue (.rise l c) π s H :=
  ⟨a.legal,a.whereAt⟩

end

end Upper

end NR53.Wedge.Spin.Deferred
