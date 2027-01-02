import NR15.Tier.QvLinks
import NR53.SwapRoot
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir.Fast
open Contacts Finset
open NR53.Branched Rescan.Period Rescan.Period.Partition Phys Wedge Wedge.Recover
open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested
open Matrix Skew
open scoped Classical
variable {n : ℕ} {F : Type} [Field F] [DecidableEq F]
  {α : Structure (Fin n)} {c : Upper (Fin n)}
  {π f σ : Fin n → ℤ} {root pin ρ : Fin n → Fin n}
  {s : Fin n → Bool} {r : Bool}
  {P : FamilyOut F (Fin n)}
  {A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
  {A : Form F (Fin n → F)} {i j : Fin n}

open Book.Double
variable {u : Supply F} {live : Mem Bool} {δ : ℝ} {solve : Book.Solver F} {k : ℕ}

open NR15.Tier.Track NR15.Height


variable {S : FamilyOut F (Fin n)} {κ : Archive F (Fin n)} {y : Packing.Choice}

theorem River.stream {h : Kit n u} {t : ℕ} (q : River h t α f σ S A₀) :
    Flow h.graph.h t α f σ S A₀ := by
  refine ⟨⟨q.packed.layout,q.packed.whole,?_⟩,q.aligned,q.closed,q.stable,q.together⟩
  obtain ⟨Θ,D,a,b⟩ := q.packed.data
  exact ⟨Θ,D,a,fun i e => (b i e).toClerk⟩

def Limit (κ : Archive F (Fin n)) (π : Fin n → ℤ) (Δ : Finset (Fin n)) : Prop :=
  ∀ ⦃τ β cut⦄, Regraded κ τ β π (↑Δ) → Touches τ cut (↑Δ) →
    ∑ i ∈ range τ.count, tally τ cut i ≤ 24*(Δ.card:ℤ)+8

structure Verified (κ : Archive F (Fin n)) (π : Fin n → ℤ)
    (L : Set (Fin n)) (bits : Fin n → Bool) (P : FamilyOut F (Fin n))
    (A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F))
    (f : Fin n → ℤ) (A : Form F (Fin n → F)) (y : Packing.Choice) : Prop
    extends Verdict L bits P A₀ f A y where
  cost : y.1 = true → Limit κ π (labels n y)

theorem verified {L : Set (Fin n)}
    (v : Verdict L s S A₀ f A y) (d : NR15.Tier.Track.Sub S P)
    (z : Rated κ π 0 κ.count L f A₀ S)
    (b : ValidAt L P f σ) (g : Legal f σ A) :
    Verified κ π L s P A₀ f A y := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro r
    obtain ⟨W,u,h,k,t,w,b,x,a,o,j,f,p,l⟩ := v.success r
    exact ⟨W,u,h,k,t,w,b,x,a,d.sub o,j,f,p,l⟩
  · rintro h Z p k ⟨x,m,w⟩
    have s₀ : generatedBy S ≤ LinearMap.ker (testAxes (exactForm f A) Z) :=
      Submodule.span_le.mpr fun a g => LinearMap.mem_ker.mpr (Classical.byContradiction fun e =>
        v.failure h Z p k ⟨a,g,e⟩)
    exact w (LinearMap.mem_ker.mp (s₀ (d.complete (Submodule.subset_span m))))
  intro e τ β cut rev hit
  obtain ⟨W,_,_,_,_,w,b₀,x,a,o,j,f₀,p,l⟩ := v.success e
  have resp := (b.sound.bound (d.sub o)).1
  have nz := (root_tight resp g j f₀).1
  have end₀ : Ended τ cut 0 κ.count none := rev.count ▸ Ended.root τ cut 0
  have q := (z rev hit end₀ o p).finish resp nz
  have h : marks L (↑(labels n y)) = labels n y := by
    ext i
    simp [marks]
    exact fun v => l v
  rw [Cost,Nat.Ico_zero_eq_range,h] at q
  rw [rev.count]
  exact q

end NR53.Recovery.Mid.Fir.Fast
