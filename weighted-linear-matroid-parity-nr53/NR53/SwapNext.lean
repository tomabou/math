import NR53.SwapRule

/-! One branch returns a change of coordinates which can be composed directly with the other branches at the parent. -/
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
variable [DecidableEq I] {p s q t u d : I → ℤ} {w b : ℤ} {x y : Ext F (I → F)}
  {i j k a : I} {l : ℤ} {X Y : List I} {v : I → F}
  {T U : Ext F (I → F) →ₗ[F] Ext F (I → F)}
  {A : Form F (I → F)} {L : Set I}
variable [Fintype I] {M N : Submodule F (Ext F (I → F))}
  {G R : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable {h : v j = 1}
  {δ : I → F}
namespace LocalStep
variable (c : LocalStep A v h E T X Y p s q t k)

section

include c
local notation "B₁" => reform A v h E X Y
local notation "μ" => LinearMap.comp (LinearEquiv.toLinearMap (LinearEquiv.symm (toggle F X))) T
local notation "φ" => LinearEquiv.toLinearMap (toggle F Y)
variable {P₀ Q₀ P₁ : FamilyOut F I} {Z Z' : Set (Ext F (I → F))}

theorem sends (f : WithinAxes E L) (m : ∀ i ∈ X, i ∈ L) (o : j ∈ L) (w : k ∈ L) :
    WithinAxes B₁ L := by
  have y : ∀ i ∈ Y, i ∈ L := by
    have z := c.boundary
    clear c
    cases z with
    | keep => simp
    | move i _ => simp [o,w]
  exact f.chain (((WithinAxes.turning m).back.chain
    (WithinAxes.lifting o)).chain (WithinAxes.turning y))

theorem same_else (g : AgreesAway q t (twist X p) (twist X s) L)
    (m : ∀ i ∈ X, i ∈ L) (o : j ∈ L) (w : k ∈ L) :
    AgreesAway q t (twist Y p) (twist Y s) L := by
  intro i b
  have x : i ∉ X := fun e => b (m i e)
  have y : i ∉ Y := by
    have z := c.boundary
    clear c
    cases z with
    | keep => simp
    | move k _ => simp [show i ≠ j from by rintro rfl;exact b o,
        show i ≠ k from by rintro rfl;exact b w]
  simpa only [twist,ite_eq_right x,ite_eq_right y] using g i b

theorem return_to_parent (e : 0 < l) (hj : j ∈ L) (hk : k ∈ L) (ha : a ∈ L)
    (n : Normal B₁ q t (twist Y p) (twist Y s) a k l δ R)
    (g : Rule E T L q t (twist X p) (twist X s)) (m : ∀ i ∈ X, i ∈ L)
    (u : Remote R L) (b : Generated M q t)
    (old : (M.map μ).map (peak p A j v) = Submodule.span F (stars F j L))
    (fresh : M.map (peak q (form B₁) a δ) = Submodule.span F (stars F a L)) :
    ∃ H : Op, Rule R H.toLinearMap L (stretch q a l) t
      (stretch (twist Y p) k l) (twist Y s) ∧
      (Submodule.span F (stars F a L)).map H.toLinearMap = Submodule.span F (stars F k L) := by
  obtain ⟨H,r,_,_⟩ := n.transfer
  exact ⟨H,⟨r,WithinAxes.stays n (c.sends g.support m hj hk) ha,
    preserve_stretched (c.same_else g.away m hj hk) ha hk,u⟩,
    c.passes n r e hj hk b old fresh⟩

end

/-! P.14 local branch theorem. A nonvanishing pivot with coherent child transfers determines a reusable pin, valid at every positive length. -/
section

include c
local notation "B₁" => reform A v h E X Y
local notation "μ" => LinearMap.comp (LinearEquiv.toLinearMap (LinearEquiv.symm (toggle F X))) T
local notation "φ" => LinearEquiv.toLinearMap (toggle F Y)
variable {P₀ Q₀ P₁ : FamilyOut F I} {Z Z' : Set (Ext F (I → F))}

structure Rebuilt (A : Form F V) (v : I → F) (h : v j = 1) (E : Op) (X Y : List I)
    (p s q t : I → ℤ) (k a : I) (l : ℤ) (δ : I → F) (R : Op) (L : Set I)
    (P₁ : FamilyOut F I) : Prop where
  pin : a ∈ L
  normalized : Normal (reform A v h E X Y) q t (twist Y p) (twist Y s) a k l δ R
  supported : ∀ i ∉ L, δ i = 0
  contacts : ∀ i ∉ L, (form (reform A v h E X Y)).val (axis F i) = 0
  carries : ∃ H : Op, Rule R H.toLinearMap L (stretch q a l) t
      (stretch (twist Y p) k l) (twist Y s) ∧
      (Submodule.span F (stars F a L)).map H.toLinearMap = Submodule.span F (stars F k L)
  valid : ∀ l' : ℤ, 0 < l' → Realizes (stretch q a l') t
    (installed P₁ q (form (reform A v h E X Y)) a δ) (stars F a L)

theorem branch
    (b : vac (B₁ 1) ≠ 0) (prefer : I → Prop) (e : 0 < l)
    (hj : j ∈ L) (hk : k ∈ L) (x : ∀ i ∈ X, i ∈ L)
    (off : Remote (liftAt A j v h) L)
    (u₀ : Realizes p s P₀ Z) (u : Related P₀ Q₀ (single j v A))
    (f : Realizes (stretch p j l) s Q₀ (stars F j L))
    (g : Rule E T L q t (twist X p) (twist X s))
    (y : Realizes q t P₁ Z') (loc : ∀ x ∈ Z', OnAxes L x)
    (w : (Submodule.span F Z').map μ = Submodule.span F Z) :
    let m := middle c.spin b
    ∃ (a : I) (R : Op), Rebuilt A v h E X Y p s q t k a l
      (PivotAt.rho m q a k l) R L P₁ ∧
      ((∃ d, prefer d ∧ PivotAt m q t (twist Y p) (twist Y s) d k l) → prefer a) := by
  obtain ⟨a,R,n,z⟩ := c.normalize_at b e prefer
  have t₀ := c.remote off g.remote x hj hk
  obtain ⟨ha,out⟩ := c.in_block b t₀ hk n
  have v₀ := generated_real y
  have old := earlier_span c.odd c.contact c.allowed e u₀ u f
  rw [← w] at old
  have fresh := c.full n e hj hk ha v₀ (fun _ d => OnAxes.in_span d loc) old
  refine ⟨a,R,⟨ha,n,fun _ d => t₀.vanishing hk c.spin b d,
    fun _ d => t₀.no_contact d,?_,?_⟩,z⟩
  · exact c.return_to_parent e hj hk ha n g x out v₀ old fresh
  · exact fun _ m => installed_valid c.nextOdd n.legal n.allowed y fresh m

end

end LocalStep
end Spin

end NR53.Wedge
