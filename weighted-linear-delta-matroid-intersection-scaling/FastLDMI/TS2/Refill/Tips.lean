import FastLDMI.TS2.Refill.Reduced

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Refill

open Compress Projection
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time fill fill_val fill_time cell cell_val cell_time)
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K] [DecidableEq K]
    {m n l c N C : ℕ} {s : Slots V} {h p i j r : V} {w : V → ℕ}
    {B β : Matrix V V K} {f y : V → K} {R J : Finset V}
    {e : Fin m → V} {π : V → Fin m} {t : Slots (Fin m)}
    {k b q : Fin m} {Y : Record (Fin m) K} {a : Axis (Fin m)}
    {D : Finset (Fin m)} {X G : Matrix (Fin m) (Fin m) K}
    {L : List (Fin m)} {v : Fin m → ℕ}

def normalized (G : Matrix (Fin m) (Fin m) K) :=
  Matrix.of fun j => (G j j)⁻¹ • G j - Star.unitVec K j

def lifted (e : Fin m → V) (π : V → Fin m) (X : Matrix (Fin m) (Fin m) K) :=
  Matrix.of fun i => Projection.lift e (X (π i))

def Responds (t : Slots (Fin m)) (A : Matrix (Fin m) (Fin m) K) (g : Fin m → K)
    (D : Finset (Fin m)) (G : Matrix (Fin m) (Fin m) K) :=
  ∀ i y, t.Success A g (insert i D) y ↔ y ⬝ᵥ G i ≠ 0

theorem normalize_dot (k : Fin m) (y : Fin m → K) (G : Matrix (Fin m) (Fin m) K) :
    y k + y ⬝ᵥ normalized G k = (G k k)⁻¹ * (y ⬝ᵥ G k) := by
  change _ + _ ⬝ᵥ (_ • G k - Star.unitVec K k) = _
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,Star.dot_unit]
  ring

theorem tips (v : Skeleton s h R w B f β) (z : Scope e s t (Core s h R))
    (p : Function.LeftInverse π e) (u : Top s h w B f (D.image e))
    (n : Responds t (B.submatrix e e) (f ∘ e) D G) :
    Tips B (room s h (D.image e)) f R (lifted e π (normalized G)) := by
  have g (r) (m : r ∈ R) : e (π r) = r := by
    obtain ⟨j,rfl⟩ := z.mem.mp (mem_union_right _ m)
    rw [p j]
  have eq (r) (m : r ∈ R) (y : V → K) :
      KernelTest B (insert r (room s h (D.image e))) f y ↔
        (y ∘ e) ⬝ᵥ G (π r) ≠ 0 := by
    rw [←u.1.split v.toValid (v.fresh _ m),←n,z.success,image_insert,g _ m]
  have value (r) (m : r ∈ R) : G (π r) (π r) ≠ 0 := by
    have t := (eq r m (Star.unitVec K r)).mp
      ((u.1.split v.toValid (v.fresh _ m)).mp
        ((u.1.unit v.toTotal (v.fresh _ m)).mpr u.2.1))
    have q : Star.unitVec K r ∘ e = Star.unitVec K (π r) := by
      funext i
      have eq : e i = r ↔ i = π r :=
        ⟨fun h => z.inj (h.trans (g _ m).symm),fun h => h.symm ▸ g _ m⟩
      simp [Star.unitVec,Pi.single_apply,eq]
    rw [q,Star.unit_dot] at t
    exact t
  have y' (r) (m : r ∈ R) (y : V → K) :
      KernelTest B (insert r (room s h (D.image e))) f y ↔
        y r + y ⬝ᵥ lifted e π (normalized G) r ≠ 0 := by
    change _ ↔ y r + y ⬝ᵥ lift e (normalized G (π r)) ≠ 0
    rw [eq r m,Projection.lifted,show y r = (y ∘ e) (π r) from
      (congrArg y (g _ m)).symm,normalize_dot,mul_ne_zero_iff, and_iff_right (inv_ne_zero (value _ m))]
  refine ⟨fun r n m => v.fresh r n (u.1.room v.toValid m),?_,y'⟩
  intro r m j l
  by_cases k : j = r
  · subst j
    change lift e (normalized G (π r)) r = _
    conv => lhs;arg 3;rw [←g r m]
    rw [lift_here z.inj]
    simp [normalized,value r m]
  by_contra h
  have a := testMem ((y' r m (Star.unitVec K j)).mpr (by simpa [Star.unit_dot,Ne.symm k] using h))
  exact l ((mem_insert.mp a).resolve_left k)

end Refill

end
end FastLDMI.TS2
