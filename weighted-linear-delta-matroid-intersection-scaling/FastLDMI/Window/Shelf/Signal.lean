import FastLDMI.Window.Shelf.Axes

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Shelf
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric Numeric.Dispatch Ferry Recode Dock
variable {T I W K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
  [DecidableEq W] [Field K]
  {B : Tree T W} {S : Chart T I K} {D E : MatrixD (Axes T I) W}
  {P : Tier.Book (Axes T I) K} {Y : Tier.Bin (Axes T I) K}
  {L M : Polar.Change (Axes T I) K}
  {x y z : Store (Axes T I) K} {F J : Finset W} {t : Finset T}
  {A : Mat (Axes T I) K} {X : Matrix (Axes T I) (Axes T I) K}
  {u c θ l : ℤ} {d n N : ℕ} {i j : T} {a : Axes T I}
  {R : Axes T I → Prop} {σ τ : W → ℕ}
  {h : Axes T I → Bool}
  {β : MM.Bank} {ε γ : ℝ}
open scoped Classical

variable {U : Type} [Fintype U] [DecidableEq U] {w : W}
    {C : Finset (Axes T I)} {e : U → Axes T I} {g : Axes T I → U}
    {s : Finset U} {v : Axis U} {p : U} {Y₀ : Store U K} {H H₀ : Polar.Change U K}
    {A₀ : Matrix U U K} {κ m b r : ℕ} {j₀ : ℤ}
    {y₀ : Numeric.Face T I K} {α : I → ℤ} {f : Tier.Install.Snapshot T I K}
    {data : LDMI.Check.Data T I} {order : List W}
    {Q : Arbor.Input (Axes T I) K}

variable (q₀ : Start B D S x X n) (k₀ : Here B D S w e g s)

open Dock (ice)
variable (p₀ : Trip (Tier.plain (portion e g (plant S))) .empty (Dock.all U) s 0 u
    (ice (portion e g (plant S)).mate s (view e g x) u) H l Y₀ H₀ A₀)

theorem pair_gap {o : Finset I} {z : Axes T I → ℤ}
    (h : i ∈ S.live) (k : j ∈ S.live) (g₀ : i ≠ j)
    (a : z (inl i) = -(2*S.price i)-l) (b : z (inl j) = -(2*S.price j)-l) :
    residual S z {i,j} o = 2*(S.gap {i,j} o - l) := by
  rw [Arbor.residual,Chart.gap,sum_pair g₀,sum_pair g₀,a,b]
  ring

include k₀ p₀

theorem changed (h : p ∈ s) :
    Y₀.q p = x.q (e p) - l := by
  rw [Ferry.singles p₀ (single k₀) (single k₀ _ h),if_pos h,Dock.clean _ _ _ _ _ h]
  rfl

include q₀

theorem active_fee (h : i ∈ S.live) (k : B.pos i = w) :
    Y₀.q (g (inl i)) = -(2*S.price i)-l := by
  rw [changed k₀ p₀ (present q₀ k₀ h k),k₀.sector.back _ (here q₀ h k),q₀.price _ h]

theorem failed (y : Forest (portion e g (plant S)) All Y₀ (A₀ * X.submatrix e e))
    (a : ¬Stopped Y₀.m (tight Y₀.q Y₀.B) s) :
    B.AtGap S w l := by
  obtain ⟨p,h,t,b,m,r⟩ := k₀.sector.liftPrice (whole q₀ k₀.loc) q₀.alt y (single k₀) a
  obtain ⟨i,v,d,v₀⟩ := local_active k₀ h
  obtain ⟨j,c,o,j₁⟩ := local_active k₀ b
  have e₁ : i ≠ j := by
    intro h;apply m;apply k₀.sector.inj;rw [v₀,j₁,h]
  have f₁ : Arbor.Equality (plant S) (Y₀.q ∘ g) (terms I {i,j}) := by
    rw [show terms I {i,j} = {e p,e t} by simp [terms,v₀,j₁]]
    exact r _ (congrArg _ (k₀.sector.right p)) (congrArg _ (k₀.sector.right t))
  obtain ⟨r,p,g₀⟩ := (zero_residual S _ _).mp f₁
  refine ⟨i,j,r,e₁,d,o,⟨by grind,p⟩,?_⟩
  rw [pair_gap v c e₁ (active_fee q₀ k₀ p₀ v d) (active_fee q₀ k₀ p₀ c o)] at g₀
  omega

end Shelf

end
end FastLDMI.Gliding
