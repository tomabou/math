import NR53.TraceWalk

/-! Response coordinates detect exactly the pair price and imbalance. Every nonpivot axis has such a witness by the star span. -/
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
open scoped Classical
variable {Dₐ Dᵦ : Matrix I I F} {o o' : ℕ} {Δ : Set I}

section

set_option linter.unusedSectionVars false
variable {X₀ X₁ : Finset (Ext F (I → F))} {z₁ z₂ : Ext F (I → F)}
  {n m : ℕ}

theorem response_axis (n : j ≠ i) :
    response (coord F j) (basisElt F i * basisElt F j) = -(axis F i) := by
  rw [basisElt,basisElt,response_pair]
  simp [coord,axis,n]

theorem on_boundary (u : Exposure (stretch p j l) s w b x y)
    (n : j ≠ i) (r : response (coord F j) y i ≠ 0) :
    w = p j + p i ∧ b = s j + s i := by
  obtain ⟨e,z,_⟩ := prices_at u (.move i n) (by rw [test_at n]; exact neg_ne_zero.mpr r)
  simpa [weight_cons,weight] using And.intro e.symm z.symm

theorem touches (h : Realizes (stretch p j l) s P₀ (stars F j L)) (v : i ∈ L) (n : j ≠ i) :
    ∃ w b x y, P₀ w b x y ∧ w = p j + p i ∧ b = s j + s i := by
  by_contra z
  have t : basisElt F i * basisElt F j ∈ Submodule.span F (tightSet P₀) := by
    rw [h.span]
    exact Submodule.subset_span (.inr ⟨i,v,Ne.symm n,rfl⟩)
  have f (d : D) (a : d ∈ Submodule.span F (tightSet P₀)) : response (coord F j) d i = 0 := by
    induction a using Submodule.span_induction with
    | mem y d =>
      obtain ⟨w,b,x,u⟩ := d
      exact Classical.byContradiction fun q => z ⟨_,_,_,_,u,on_boundary (h.bound u).1 n q⟩
    | zero => simp
    | add _ _ _ _ r t => simp [r,t]
    | smul c _ _ r => simp [r]
  have a := f _ t
  rw [response_axis n] at a
  simp [axis] at a

end

/-! Even total costs on the original pairs force matching parity of the exposed prices at every hub. -/
section

set_option linter.unusedSectionVars false
variable {X₀ X₁ : Finset (Ext F (I → F))} {z₁ z₂ : Ext F (I → F)}
  {n m : ℕ}

def Structure.EvenFees : Structure I → (I → ℤ) → Prop
  | .void, _ => True
  | .pair j i, π => (π i + π j) % 2 = 0
  | .merge α β, π => α.EvenFees π ∧ β.EvenFees π
  | .stretchBy _ α, π => α.EvenFees π

theorem Structure.EvenFees.congr (y : α.EvenFees π) (u : ∀ i ∈ α.zone, π i = q i) :
    α.EvenFees q := by
  induction α with
  | void => trivial
  | pair j i =>
    change (q i + q j) % 2 = 0
    rw [← u i (.inr rfl),← u j (.inl rfl)]
    exact y
  | merge α β v w =>
    exact ⟨v y.1 (fun _ h => u _ (.inl h)),w y.2 (fun _ h => u _ (.inr h))⟩
  | stretchBy _ _ z => exact z y u

def EvenCost (P₀ : FamilyOut F I) := ∀ {w b x y}, P₀ w b x y → w % 2 = 0

theorem Built.parity (c : Built r α π p s P₀ A₀) (u : α.EvenFees π) :
    EvenCost P₀ := by
  induction c with
  | void =>
    rintro _ _ _ _ ⟨rfl,_⟩
    rfl
  | @pair i j π p s _ g _ =>
    rintro _ _ _ _ (⟨rfl,_⟩|⟨k,h,q,rfl,_⟩)
    · rfl
    have e : k = i := (Set.mem_insert_iff.mp h).resolve_left q
    subst k
    rw [← g _ h,← g _ (.inl rfl)]
    exact u
  | merge _ _ _ x y =>
    rintro _ _ _ _ ⟨_,_,_,_,_,_,_,_,a,b,rfl,_⟩
    have e := x u.1 a
    have f := y u.2 b
    omega
  | raise _ _ _ _ _ _ _ _ _ x =>
    rintro _ _ _ _ ⟨_,_,e,_⟩
    exact x u e
  | adjust _ _ g x => exact x (u.congr (fun _ h => (g _ h).1.symm))

theorem EvenCost.same (v : EvenCost P₀)
    (u : Realizes (stretch p j l) s P₀ (stars F j L)) (e : i ∈ L) :
    p i % 2 = p j % 2 := by
  by_cases h : j = i
  · rw [h]
  obtain ⟨w,b,x,y,q,z,_⟩ := touches u e h
  have k := v q
  omega

end

end Spin

end NR53.Wedge
