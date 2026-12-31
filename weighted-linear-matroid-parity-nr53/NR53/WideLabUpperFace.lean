import NR53.WideLabUpperSite
import NR53.WideLabCompact

/-! D.2. A moving pin can be handled uniformly, including the identity case. The order used here cancels the old flip directly. -/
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
variable {J₀ J₁ C : Form F (I → F)} {R₀ R₁ : FamilyOut F I}
variable {T₀ T₁ : Set I} {M₀ M₁ : (I → F) ≃ₗ[F] (I → F)}
variable {b₀ b₁ : I} {p₀ s₀ : I → ℤ}

def turn (j k : I) : List I := if j = k then [] else [k,j]

theorem turn_mem (j k i : I) : i ∈ turn j k ↔ j ≠ k ∧ (i = j ∨ i = k) := by
  by_cases h : j = k <;> simp [turn,h,or_comm]

theorem turn_grades (a j k : I) (p : I → ℤ) (l : ℤ) :
    twist (turn j k) (stretch (edge a j p) j l) = stretch (edge a k p) k l := by
  by_cases h : j = k
  · subst k
    ext i
    simp [twist,turn]
  ext i
  by_cases u : i = k
  · subst i
    simp [twist,turn,stretch,edge,switch,h,Ne.symm h]
    ring
  by_cases v : i = j
  · subst i
    simp [twist,turn,stretch,edge,switch,h,Ne.symm h]
    ring
  simp [twist,turn,stretch,edge,switch,h,u,v,Ne.symm u,Ne.symm v]

theorem turn_signs (a j k : I) (p : I → ℤ) :
    twist (turn j k) (edge a j p) = edge a k p := by
  by_cases h : j = k
  · subst k
    ext i
    simp [twist,turn]
  rw [turn,ite_eq_right h,move_edge a p h]

theorem turn_price (a j k : I) (p : I → ℤ) (l : ℤ) :
    weight (stretch (edge a j p) j l) (turn j k) = gap a k p - gap a j p := by
  by_cases h : j = k
  · subst k; simp [turn,weight]
  rw [turn,ite_eq_right h,move_price a p h]

theorem turn_keeps (r : Compact L T₀ p s a j M₀ H G) (u : k ∈ L) :
    Compact L T₀ p s a k M₀ H (G.trans (toggle F (turn j k))) := by
  by_cases h : j = k
  · subst k
    rw [turn,ite_eq_left rfl]
    exact r
  rw [turn,ite_eq_right h]
  exact r.move h u

theorem turn_effect (a j k : I) (M₀ : (I → F) ≃ₗ[F] (I → F)) (K : Form F V) :
    (bundle a j M₀ K).trans (toggle F (turn j k)) = bundle a k M₀ K := by
  by_cases h : j = k
  · subst k
    rw [turn,ite_eq_left rfl]
    rfl
  rw [turn,ite_eq_right h,bundle_move]

/-! D.3. Ordered toggles represent the parity of selections with only a global nonzero scalar sign. -/
def Alike (B E : Op) := ∃ u : F, u ≠ 0 ∧ ∀ z, B z = u • E z

theorem Alike.refl (B : Op) : Alike B B := ⟨1,one_ne_zero,fun z => (one_smul F (B z)).symm⟩

theorem Alike.trans (g : Alike A₀ B) (k : Alike B E) : Alike A₀ E := by
  obtain ⟨u,g,h⟩ := g
  obtain ⟨v,k,t⟩ := k
  exact ⟨u*v,mul_ne_zero g k,fun z => by rw [h,t,mul_smul]⟩

theorem Alike.join (a : Alike A₀ B) (b : Alike A₁ E) : Alike (A₀.trans A₁) (B.trans E) := by
  obtain ⟨u,g,h⟩ := a
  obtain ⟨v,k,t⟩ := b
  exact ⟨u*v,mul_ne_zero g k,fun z => by rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,
    h,map_smul,t,mul_smul]⟩

theorem Alike.inverse (a : Alike A₀ B) : Alike A₀.symm B.symm := by
  obtain ⟨u,g,h⟩ := a
  refine ⟨u⁻¹,inv_ne_zero g,fun z => ?_⟩
  apply A₀.injective
  rw [LinearEquiv.apply_symm_apply,h,map_smul,LinearEquiv.apply_symm_apply,smul_inv_smul₀ g]

theorem toggle_perm (g : X.Perm Y) : Alike (toggle F X) (toggle F Y) := by
  induction g with
  | nil => exact Alike.refl _
  | cons i _ h => exact h.join (.refl (flip F i))
  | swap i j W =>
    by_cases e : j = i
    · subst j;exact .refl _
    refine ⟨-1,neg_ne_zero.mpr one_ne_zero,fun z => ?_⟩
    rw [neg_one_smul,toggle_cons,toggle_cons,toggle_cons,toggle_cons,Spin.exchange e]
  | trans _ _ a b => exact a.trans b

theorem toggle_append (X Y : List I) :
    toggle F (X++Y) = (toggle F Y).trans (toggle F X) :=
  LinearEquiv.ext (fun z => append X Y z)

theorem toggle_cancel (m : i ∈ X) :
    Alike (toggle F (i::X)) (toggle F (X.erase i)) := by
  have a : Alike (toggle F (i::X)) (toggle F (i::i::X.erase i)) :=
    toggle_perm (.cons i (List.perm_cons_erase m))
  have e : toggle F (i::i::X.erase i) = toggle F (X.erase i) := by
    apply LinearEquiv.ext
    intro z
    rw [toggle_cons,toggle_cons,flip_twice]
  rwa [e] at a

/-! D.3. Reusing any exposed pair twice cancels its contribution to the net reversal support. -/
theorem parity (m : X.Nodup) (n : Y.Nodup) :
    ∃ Z : List I, Z.Nodup ∧
      (∀ i, i ∈ Z ↔ i ∈ X ∧ i ∉ Y ∨ i ∈ Y ∧ i ∉ X) ∧
      Alike (toggle F (X++Y)) (toggle F Z) := by
  induction X with
  | nil => exact ⟨Y,n,by simp,.refl _⟩
  | cons i X ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp m
    obtain ⟨Z,t,u,v⟩ := ih b
    have k : Alike (toggle F ((i::X)++Y)) (toggle F (i::Z)) := v.join (.refl (flip F i))
    by_cases h : i ∈ Z
    · refine ⟨Z.erase i,t.erase _,?_,k.trans (toggle_cancel h)⟩
      intro j
      by_cases f : j = i
      · subst j
        simp [t.not_mem_erase,(u i).mp h |>.resolve_left (fun e => a e.1) |>.1]
      rw [List.mem_erase_of_ne f,u]
      simp [f]
    refine ⟨i::Z,List.nodup_cons.mpr ⟨h,t⟩,?_,k⟩
    intro j
    by_cases f : j = i
    · subst j
      simp [show i ∉ Y from fun r => h ((u i).mpr (.inr ⟨r,a⟩))]
    rw [List.mem_cons,u]
    simp [f]

end Upper

end NR53.Wedge.Spin.Deferred
