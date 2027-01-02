import NR15.Capture.Pull

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Capture


open NR53 Matrix Finset Module Skew NR53.Branched
open NR53.Wedge NR53.Wedge.Spin
open scoped Classical symmDiff
variable {F : Type} [Field F] {r p n m : ℕ}
  {A : Mat F r p} {J V K : Selection p} {S T : Selection r}
  {a : Layout p S n} {b : Layout p T m}
  {D : Chart.Marks F}
  {u v : Ext F (Fin n → F) →ₗ[F] F}
  {x y : Ext F (Fin n → F)} {B : Wedge.Form F (Fin n → F)}
  {z w : Fin n → F} {i j : Fin n} {L : Set (Fin n)}
local notation "Vec" => Fin n → F
local notation "W" => Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F

variable {X : Matrix (Fin n) (Fin n) F} {G : Wedge.Form F (Fin n → F)}
  {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f : (Fin n → F) →ₗ[F] (Fin n → F)} {q : Fin n → F × F}
  {v₀ : Branched.Addr} {l₀ : Ordinary.Answer} {w₀ : Chart.MixTable F}


theorem fixed_in (h : ∀ i ∈ L, X i = axis F i) (a : OnAxes L x) : push (applyRows X) x = x := by
  induction a with
  | unit => rw [map_one]
  | zero => rw [map_zero]
  | add _ _ a b => rw [map_add,a,b]
  | scale c _ a => rw [map_smul,a]
  | left v _ a => rw [map_mul,basisElt,push_gen,rows_at,h _ v,a]

theorem commute (w : WithinAxes E L) (g : Remote E L)
    (h : ∀ i ∈ L, X i = axis F i) (r₀ : ∀ i ∈ L, ∀ j ∉ L, X j i = 0)
    (x : W) : E (push (applyRows X) x) = push (applyRows X) (E x) := by
  let R := (Wedge.push (applyRows X)).toLinearMap
  suffices y : E.toLinearMap.comp R = R.comp E.toLinearMap from LinearMap.congr_fun y x
  apply term_ext
  intro Y
  obtain ⟨Z,T,u,d,p⟩ := split_axes Y Lᶜ
  obtain ⟨c,b⟩ := term_perm (F:=F) u
  have m : OnAxes Lᶜ (term F Z) := term_in d
  have k : OnAxes L (term F T) := term_in (by simpa using p)
  have v : OnAxes Lᶜ (push (applyRows X) (term F Z)) := by
    refine push_axes m ?_
    intro i t
    rw [rows_at]
    exact on_generator fun j e => r₀ _ (by simpa using e) _ t
  have n₀ : term F (Z++T) = term F Z * term F T := word_append _ _ _
  change E (push (applyRows X) (term F Y)) = push (applyRows X) (E (term F Y))
  rw [b,n₀,map_smul,map_smul,map_smul,map_smul,g.product m,map_mul (Wedge.push _),map_mul (Wedge.push _),fixed_in h k,
    fixed_in h (w (Set.Subset.refl _) k),g.product v]

theorem alter (w : WithinAxes E L) (g : Remote E L)
    (h : ∀ i ∈ L, X i = axis F i) (r₀ : ∀ i ∈ L, ∀ j ∉ L, X j i = 0)
    (eq : physical G = Repair.transport X (physical B)) (x : W) :
    scalarRow B (E (push (applyRows X) x)) = scalarRow G (E x) := by
  rw [commute w g h r₀,pulled eq]

end NR15.Capture
