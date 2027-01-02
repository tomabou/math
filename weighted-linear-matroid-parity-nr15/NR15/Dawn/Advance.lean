import NR15.Dawn.Lift
import NR15.Dawn.Begin
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Dawn

open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n}
  {ι : Type*} {price : ι → ℝ}
open Matrix
variable {X : Type} {τ : Reprice.Task X n} {R T : ℕ} {v v' : Grid F}
  {r : Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}


def out (f : Mem Bool) (z : Cabinet F) (v : Grid F) (R T : ℕ) (e : Middle.Segment) :=
  let y := sweep (lit f z v R T e,v)
  (unturn y.1 T e,y.2)

set_option maxHeartbeats 950000 in
theorem ascend (g : Mask r f) (w : Eligible r τ e z v R T
    (transport D (transport r.change K)) M (D *ᵥ r.source))
    (d₀ : Internal r.child D) (c : Carries r.price (evalAt n z.1.1.1.2) D)
    (u : Preserves D r.side r.side) :
    let y := out f z v R T e
    ∃ G N, Settled r τ z y.1 y.2 (transport D (transport r.change K)) G M N ∧
      Carries r.old (evalAt n y.1.1.1.1.2) (G*D*r.change) := by
  obtain ⟨_,_,_,_,_,_,_,b,t⟩ := Dawn.start g w
  obtain ⟨G,N,h,k,j⟩ := t.finish
  rw [b] at h
  have a := lift h
  have z₀ := settle w a k (Dawn.safe g w h j)
  exact ⟨G,N,z₀,reassemble w.fit d₀ c u a z₀.sides⟩

theorem returned (g : Mask r f) (w : Eligible r τ e z v R T K M x) :
    let y := out f z v R T e
    ∃ G N, Settled r τ z y.1 y.2 K G M N := by
  obtain ⟨_,_,_,_,_,_,_,b,t⟩ := Dawn.start g w
  obtain ⟨G,N,h,k,j⟩ := t.finish
  rw [b] at h
  exact ⟨G,N,settle w (lift h) k (Dawn.safe g w h j)⟩


end NR15.Dawn
