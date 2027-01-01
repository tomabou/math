import FastLDMI.Window.Epoch.Travel
import FastLDMI.Tier.Walk
import FastLDMI.Tier.Weak.Reset

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Ferry
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j k : V} {F t : Finset V} {m : V → V}
  {u θ c l : ℤ} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {A B X : Matrix V V K} {M L : Polar.Change V K}
  {x y z : Store V K} {v : Axis V} {n b d : ℕ} {R : V → Prop}
  {D : Decision V K} {s : Scan.State (H V) K}

variable {E G : Type} {g : V → E} {a : E → E → ℤ} {r : V → ℤ} {h : V → G} {w : G → G → ℤ}

theorem mirror (v₀ : Conform.Mirror P Y x y A) (b : Placed g a x.toBed) :
    Placed g a y.toBed := by
  have same {i j} (e : x.m i = x.m j) : g i = g j := by rw [← b.fixed i,e,b.fixed]
  refine ⟨fun i => same ((v₀.labels _ _).mpr (v₀.fixed i)),?_⟩
  intro i j p
  obtain ⟨u,w,r,t,z,p,q⟩ := v₀.around p
  have l := b.price z
  rw [same r,same t] at l
  exact l.trans (add_le_add p q)

theorem exact_bed (m₀ : Tier.Move P Y x L D u θ) :
    (move P.mate x D u).toBed = (advance P.mate x D u).toBed := by
  change Bed.mk _ _ _ = Bed.mk _ _ _
  exact congrArg₂ (fun a b => Bed.mk a (advance P.mate x D u).q b) (same_m m₀) (same_B m₀)

theorem scope (p : Step P Y R t c θ x L D) (b₀ : Placed g a x.toBed)
    (z₀ : ∀ i j, g i ≠ g j → 0 < a (g i) (g j)) :
    Motion.Scope x.m g t D :=
  p.district (b₀.price.localize z₀) b₀.fixed

theorem transfer (p : Step P Y R t c θ x L D)
    (b₀ : Placed g a x.toBed) (z₀ : ∀ i j, g i ≠ g j → 0 < a (g i) (g j))
    (q : Retreat g a h w r 1 t) : Placed h w (move P.mate x D 1).toBed := by
  rw [exact_bed p.motion]
  exact p.motion.placed (scope p b₀ z₀) q b₀

theorem untouched (p : Step P Y R t c θ x L D)
    (b₀ : Placed g a x.toBed) (z₀ : ∀ i j, g i ≠ g j → 0 < a (g i) (g j))
    (k : ∀ j ∈ t, g j ≠ g i) : D.mode i = .off := by
  by_contra u
  obtain ⟨j,v,r⟩ := (scope p b₀ z₀).live u
  exact k j v r

theorem stationary (p : Departure x t s P Y L D u c θ)
    (b₀ : Placed g a x.toBed) (z₀ : ∀ i j, g i ≠ g j → 0 < a (g i) (g j))
    (k : ∀ j ∈ t, g j ≠ g i) : D.mode i = .off := by
  by_contra u
  rw [p.reads] at u
  obtain ⟨j,v,r⟩ := (p.valid.input.base.scope p.stopped p.scan
    (b₀.price.localize z₀) b₀.fixed).live u
  exact k j v r

theorem total (p : Trip P Y R t c θ x L l y M A) :
    slide y.B * M = Polar.basis A * (slide x.B * L) ∧ IsUnit A.det := by
  induction p with
  | zero => simp
  | align p q ih =>
    rw [q.mirror.total,ih.1,← Matrix.mul_assoc,basis_mul]
    exact ⟨rfl,by rw [det_mul];exact q.mirror.compatible.unit.mul ih.2⟩
  | shift p q ih =>
    rw [same_B q.motion,q.motion.total,ih.1,← Matrix.mul_assoc,basis_mul]
    exact ⟨rfl,by rw [det_mul];exact q.motion.unit.mul ih.2⟩

end Ferry

end
end FastLDMI.Gliding
