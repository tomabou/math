import FastLDMI.Tier.Trail.Peers
import FastLDMI.Tier.Service.Query

/-! # Interpret a history as the support accumulated by an unfolding round -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Trail
open Polar Arbor Sectional Numeric Scaling Traverse Pulse Rewrite Install Numeric.Dynamic Flux Service
noncomputable section
variable {T I K : Type} [DecidableEq T] [DecidableEq I] [Fintype T] [Fintype I] [Field K]
  {A : Mat (Axes T I) K} {c : Record I} {U t : Finset T} {p : T → ℤ} {w : I → ℤ}
  {P Q : Book (Axes T I) K} {u u₀ : Store (Axes T I) K} {Y Z : Bin (Axes T I) K}
  {M N : Polar.Change (Axes T I) K} {C d : Finset I}
  {D : Finset (Axes T I)} {x : Traverse.State (Axes T I) K}
  {S : Selection (Axes T I) K} {o : Axes T I → ℤ}

variable {m k : ℕ} {e : Axes T I ≃ Fin m} {r : Axis (Axes T I)}
  {F : Stream.Jobs (Axes T I) K k} {J : Finset (Fin m)}
  {X : Stream.Square K m k} {R : Matrix (Fin k) (Fin m) K} {v : Reform.Archive K k m}
  {policy : Policy} {z : Route.Locus policy F} {θ : Axes T I → Axes T I}

variable {a b : ℕ} {L G W d₀ H M₀ N₀ u' s' : ℕ}
  {S₀ T₀ B₀ C₀ ε : ℝ} {g₀ : MM.Kernels}
  {f : Snapshot T I K} {j : Stream.Report (Axes T I) K r.len}


variable {V : Type} {B : Numeric.Tree T V} {α : I → ℤ} {y y' : Face T I K}
  {want : Bool} {o₀ v₀ w₀ : Finset I} {base : I → Mark} {g : Snapshot T I K}

variable [DecidableEq K]


def fee (T : Type) (w : I → ℤ) (d : Finset I) : Axes T I → ℤ :=
  Sum.elim (fun _ => 0) (Sum.elim (change d w) (change d w))

def Saved (a : ℕ) (w : I → ℤ) (o : Finset I) (f : Snapshot T I K) :=
  History a (axes ∅ (o ∆ f.saved.saved)) FastLDMI.mate
    (fee T w f.saved.saved) f.bank (beginFrom f.tree f.bank)

theorem Saved.first (a : ℕ) (w : I → ℤ) (f : Snapshot T I K) :
    Saved a w f.saved.saved f := by
  have s : axes (∅ : Finset T) (f.saved.saved ∆ f.saved.saved) = ∅ := by
    ext i
    rcases i with _|(_|_) <;> simp
  rw [Saved,s]
  exact no_hit ..

theorem Saved.visible (h : Saved a w o₀ f) (n : Known f.saved f.bank) :
    o₀ ∆ f.saved.saved ⊆ f.saved.visible :=
  fun i t => (n i).mpr (h.free _ (mem_first.mpr t))

theorem seen (p : Certified A f.saved U p w f.bank f.tree) (s : Known f.saved f.bank)
    (a : d ⊆ f.saved.visible) :
    ∀ i ∈ axes (∅:Finset T) d, f.bank.owner i = none := by
  obtain ⟨E,N,b,h⟩ := p
  rintro (i|i|i) t
  · exact (notMem_empty _ (mem_terminal.mp t)).elim
  · exact (s _).mp (a (mem_first.mp t))
  have y := mate_owner h (inr (inl i))
  rw [show E.mate = FastLDMI.mate from Witness.mate b.input] at y
  exact y.symm.trans ((s _).mp (a (mem_second.mp t)))

end
end FastLDMI.Tier.Trail
