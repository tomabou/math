import FastLDMI.Window.Shelf.Signal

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

structure Relief (B : Numeric.Tree T W) (D : MatrixD (Axes T I) W)
    (S : Chart T I K) (w : W) (x : Store (Axes T I) K)
    (X : Matrix (Axes T I) (Axes T I) K) (n : ℕ) (l : ℤ)
    (y : Store (Axes T I) K) (M : Matrix (Axes T I) (Axes T I) K) : Prop where
  applied : Recode.Applied (plant S) (· ∈ reach B D w) n X M y
  trajectory : Dock.Run (twice B) D w (· ∈ reach B D w) x y l.toNat M
  price : ∀ i ∈ S.live, B.pos i = w → y.q (inl i) = -(2*S.price i)-l

theorem weld (C : Finset (Axes T I)) (x y : Store (Axes T I) K)
    (X : Matrix (Axes T I) (Axes T I) K) :
    ∃ z, Welded (· ∈ C) x y z X := by
  exact ⟨⟨⟨fun i => if i ∈ C then y.m i else x.m i,
    fun i => if i ∈ C then y.q i else x.q i,
    Matrix.of fun i j => if i ∈ C ∧ j ∈ C then y.B i j
      else if i ∉ C ∧ j ∉ C then x.B i j else Table.inBasis X x.B i j⟩,
    fun i => if i ∈ C then y.nodes i else x.nodes i⟩,
    fun i h => ⟨if_pos h,if_pos h,if_pos h⟩,fun i h => ⟨if_neg h,if_neg h,if_neg h⟩,
    fun i j h k => if_pos ⟨h,k⟩,fun i j h k => by simp [h,k],
    fun i j h => by
      have d : ¬(i ∈ C ∧ j ∈ C) := fun t => h (iff_of_true t.1 t.2)
      have f : ¬(i ∉ C ∧ j ∉ C) := fun t => h (iff_of_false t.1 t.2)
      simp only [Matrix.of_apply,if_neg d,if_neg f]⟩

include q₀

theorem scene (b : w ∈ B.verts) (k : σ w = 0)
    (j : (twice B).Legal (σ+wait w r)) :
    Dock.Scene (twice B) D w (· ∈ reach B D w) σ r := by
  refine ⟨twice_shape q₀.valid.shape,q₀.grid.label,j,k,b,?_⟩
  intro i h
  by_contra! v
  apply h
  refine mem_filter.mpr ⟨mem_univ _,fun e d => v.trans_le ?_⟩
  have l := Dock.waiting (legal_left (show (twice B).Legal (wait w r+σ) by
    rw [add_comm];exact j))
  exact l _ d

variable {T₀ : Matrix (Axes T I) (Axes T I) K}

theorem safe (b : w ∈ B.verts) (j : (twice B).Legal (wait w l.toNat))
    (p : Relief B D S w x X n l y T₀) (d : B.AtGap S w j₀) :
    l ≤ j₀ := by
  obtain ⟨z,f⟩ := weld (reach B D w) x y T₀
  have t := scene q₀ b (r:=l.toNat) (σ:=0) rfl (by rw [zero_add];exact j)
  obtain ⟨g,u,m,e,h,k,v,rfl⟩ := d
  have j₁ := v.1 (mem_insert_self _ _)
  have j₂ := v.1 (mem_insert_of_mem (mem_singleton_self _))
  have t₁ : Dock.Positioned (twice B) D x 0 :=
    Ferry.Mobile.zero q₀.grid q₀.placed
  have a := (t.land t₁ p.trajectory p.applied f q₀.forest (sealed q₀ b)).2.forest
  have y₁ := a.toSurface.residual_nonneg q₀.alt v.2
  rw [pair_gap j₁ j₂ e
    (((f.inside _ (here q₀ j₁ h)).2.1).trans (p.price _ j₁ h))
    (((f.inside _ (here q₀ j₂ k)).2.1).trans (p.price _ j₂ k))] at y₁
  omega

end Shelf

end
end FastLDMI.Gliding
