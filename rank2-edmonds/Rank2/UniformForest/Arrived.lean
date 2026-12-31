import Rank2.UniformForest.Landing

/-! Exit certificate of the full boundary reconstruction. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Exterior

variable {Y : Memory m p} {J : Journal Y} {S : Y.Stamps} {L : Expansion m p}
    {A : Wire} {c d : ℕ} {D : Sheet m}
variable {T : Rebuild.Task A d m p} {G : Rebuild.Kit d m}
    {I : Type} [Fintype I] {f : I → Fin p} {r : Bank A (Line m) I}
    {E : Support m} {s : Pointers E p} {x : Activation.Spots m p}
    {u : Mail m p} {law : Law J}
open Activation Polynomial Internal
variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {a : Fin m → K} {z : Fin d → K}
    {N h g₀ : ℕ} {y : Storage (Rebuild.Input d m p) K}
    {C : Mid m K} {R : EntryTable m p K} {v v₀ : Probe p K}
    {P Q : ℕ[X]}

theorem arrived (hk : 2 ≤ k) (hd : Describes D Y) (law : Law J) (hu : Holds J u)
    (hg : Rebuild.Valid (recipe d m k) t P Q)
    (hp : p ≤ 4*width m) (hh : (m+1)*(2*g₀+7) ≤ h)
    (hz : Stage.Alphabet g g₀ z) (ha : Stage.Bounded g h a)
    (hc : Small g h C) (hr : Small g h R) (hv : Small g (Y.allowance g₀) v)
    (hv₀ : Small g h v₀) (hy : Y.Compatible C R v) (hj : J.Valid C R v v₀)
    (hx : Rep N _ y (Rebuild.input z a C R v v₀)) :
    let out := (berth d hk hd law hu).run (height g) y
    let bound := Rebuild.boundaryW m p t
    ∃ (l : BerthData m p) (t : Storage (Expansion.Columns m p) K)
        (a' : Expansion.Columns m p K),
      out.val = some ⟨l,t⟩ ∧ l.view.Paid J g g₀ C R a' ∧ Rep (N+bound) _ t a' ∧
      Credit N 4128 (berthExtra m) bound out.work ∧
      out.peak ≤ Rebuild.boundaryH P Q m p g₀ h := by
  have ok := (berth d hk hd law hu).ok (height g) hx
  exact ok.arrives (Rebuild.boundary_ok hg hp hh hz ha hc hr hv hv₀ hy hj)

end Exterior
end Rank2.UniformForest
