import NR15.Root.MdPanel
import NR53.WideLabUpperReadScope
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
local notation "Iso" => (I → F) ≃ₗ[F] (I → F)
variable {p s q t : I → ℤ} {L : Set I} {a b i j k : I}
  {w d l : ℤ} {x y : Ext F (I → F)}
  {B G C H : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {A Z : Form F (I → F)}
  {v : I → F} {P : FamilyOut F I}
variable {X Y : List I} {E T R U : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {h : v a = 1}
  {δ : I → F}
variable {ρ ρ' φ : I → I} {α β : Upper I} {r : Bool} {π σ π' σ' p' s' u t' : I → ℤ}
  {J Ω Ω' : Set I} {γ ξ γ' ξ' : ℤ} {Z₀ Z₁ : List I}
  {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Q P' Q' : FamilyOut F I}
variable {Δ Δ' : Set I} {z z' : Ext F (I → F)} {K : Form F (I → F)}
open Wedge.Recover


/-- The tag records the actual axes in the input word, including both
endpoints of a selected virtual arm. -/
def physical (L : Set I) (A₀ : Op) (Q : FamilyOut F I) : Tagged F I I :=
  fun J w d x y => Q w d x y ∧ (∃ X, Origin L (footprint Eq J) A₀ x X)

theorem origin_of_select (c : Upper.Build r α ρ π p s P A₀)
    (e : Upper.Select ρ α X) (f : x = B (term F X.reverse)) :
    Origin α.zone (footprint Eq X.toFinset) B x X := by
  refine ⟨c.distinct e,e.belongs,?_,e.central,f⟩
  intro i
  simp [footprint]

theorem physical_all (c : Upper.Build r α ρ π p s P A₀) :
    forget (physical α.zone A₀ P) = P := by
  funext w d x y
  apply propext
  refine ⟨fun ⟨_,u⟩ => u.1,fun u => ?_⟩
  obtain ⟨X,g,_,_,e⟩ := (c.reads w d x).mp ⟨y,u⟩
  exact ⟨X.toFinset,u,⟨X,origin_of_select c g e⟩⟩

theorem physical_rise (c : Upper.Build r α ρ π p s P A₀)
    (A : Form F (I → F)) (h : v a = 1) :
    forget (physical α.zone (A₀.trans (liftAt A a v h))
      (installed P p A a v)) = installed P p A a v := by
  funext w d x y
  apply propext
  refine ⟨fun ⟨_,u⟩ => u.1,fun u => ?_⟩
  obtain ⟨X,g,_,_,e⟩ := (c.reads.raise (l:=1) (h:=h) (A:=A) (p:=p) w d x).mp ⟨y,u⟩
  cases g with
  | high g => exact ⟨X.toFinset,u,⟨X,origin_of_select c g e⟩⟩

theorem physical_send (A₀ B G : Op) (P : FamilyOut F I) (L : Set I)
    (p s : I → ℤ) (a b : I) :
    physical L (A₀.trans B) (send P p s a b B G) =
    fun J => send (physical L A₀ P J) p s a b B G := by
  funext J w d x y
  apply propext
  constructor
  · rintro ⟨⟨x,y,t,rfl,rfl⟩,q⟩
    refine ⟨x,y,⟨t,?_⟩,rfl,rfl⟩
    obtain ⟨X,n,u,e,c,f⟩ := q
    exact ⟨X,n,u,e,c,B.injective f⟩
  rintro ⟨x,y,⟨t,q⟩,rfl,rfl⟩
  refine ⟨⟨x,y,t,rfl,rfl⟩,?_⟩
  obtain ⟨X,n,u,e,c,f⟩ := q
  exact ⟨X,n,u,e,c,congrArg B f⟩

theorem zero_physical (c : Upper.Build r α ρ π p s P A₀) :
    physical α.zone A₀ P ∅ 0 0 1 1 := by
  exact ⟨c.good.sound.empty, ⟨[],List.nodup_nil,by simp,by simp [footprint],
    fun _ => (mul_one _).trans (one_mul _).symm,c.confined.one.symm⟩⟩

end NR53.Wedge.Spin.Deferred.Nested
