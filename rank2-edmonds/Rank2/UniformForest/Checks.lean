import Rank2.UniformForest.Single

/-! Recover the two true exterior columns for every occupied root,
with a constant number of additional slot reads per job. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Exterior

variable {I : Type} {σ : I ↪ Fin m} {e : I → StripTest m p}
variable {A : Wire} {c : ℕ} {r : Road m} {u : Tags m p}
    {K : Type} [Field K] [DecidableEq K] {h : K → ℕ} {N : ℕ}

def perform (A : Wire) (r : Road m) (u : Tags m p)
    (h : K → ℕ) (v : Storage (Work A m r.size p) K) (i : Fin m) :
    Run (Option (Choice p)) :=
  match u.get i with
  | none => .step none 16
  | some s =>
    match pair s r with
    | none => .step none 160
    | some j =>
      let q := action A s r.point j h v
      ⟨q.val,q.work+160,q.peak⟩

def sheet (A : Wire) (r : Road m) (u : Tags m p) :
    Marks.Pattern (Work A m r.size p) m (Option (Choice p)) where
  step := perform A r u
  same h g x i := by
    unfold perform
    cases u.get i with
    | none => exact ⟨rfl,rfl⟩
    | some s =>
      dsimp only
      cases pair s r with
      | none => exact ⟨rfl,rfl⟩
      | some j =>
        have hs := (task A s r.point j).same h g x
        exact ⟨hs.1,congrArg (·+160) hs.2⟩

variable {τ : I → Fin 2 → Fin r.size}

theorem serves (A : Wire) (hx : Packed σ e u)
    (ht : ∀ i, pair (e i) r = some (τ i)) :
    (sheet A r u).Serves σ (fun i => (localJob A (e i) r.point (τ i)).attempt)
      256 10 := by
  intro K _ _ N h x y hy
  constructor
  · intro i
    simp only [sheet,perform,hx.atRoot,ht]
    obtain ⟨w,hw,hc⟩ := (task A (e i) r.point (τ i)).ok h hy
    exact ⟨w,hw,hc.charge (by decide)⟩
  · intro i hi
    simp only [sheet,perform,hx.absent i hi]
    exact ⟨show 16 ≤ 1024 by decide,rfl⟩

@[macro_inline] def gather [Fintype I] (A : Wire) (hx : Packed σ e u)
    (ht : ∀ i, pair (e i) r = some (τ i)) :
    FF' (Flow.assured fun i => localJob A (e i) r.point (τ i))
      (Jobs.Batch.val (σ:=σ)) 256 (62*m+16) :=
  (Jobs.assured (sheet A r u) (serves A hx ht) hx.occupies).pad (by omega)

end Exterior
end Rank2.UniformForest
