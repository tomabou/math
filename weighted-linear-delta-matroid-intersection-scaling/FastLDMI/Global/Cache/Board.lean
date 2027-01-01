import FastLDMI.Global.Cache.Padding

/-! # One controller for a fixed dimension and scalar field -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Cache
open Polar Arbor Numeric Scaling
noncomputable section
set_option synthInstance.maxSize 1800

variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] {V W : Type} [Fintype V] [DecidableEq V]
    {n m i N M R H u a β τ k c b γ δ j : ℕ}
    {F Q : Chart T I K} {X Y : Store (Axes T I) K}
    {L J : Square T I K} {G : Cargo T I K}
    {t : Finset T} {d : Finset I} {α : I → ℤ} {y : Numeric.Face T I K}
    {A : Mat (Axes T I) K} {data : Data T I}



namespace SizePlan
open Delivery
variable {ε : ℝ} {q : Arithmetic ε} {w : Axis V} {d₀ : Label m i}


open Tier.Emit Pulse

def allocate (w : Axis V) (N : ℕ) := do
  let d ← Depot.make w (fan N)
  let t ← tags (bits N)
  Pulse.join d t

theorem allocate_val (w : Axis V) (N : ℕ) :
    (allocate w N).val = (Depot.grid w (fan N),(tags (bits N)).val) := by
  simp only [allocate,bind_val,Pulse.join,Depot.make_val]

theorem allocate_time (h : w.len+1 ≤ N) :
    (allocate w N).time ≤ 200*(pad N)^2*N := by
  let a := pad N
  have p : 1 ≤ a := pad_pos N
  have s : 0 < N := by omega
  have g := bit_bound (show w.len ≤ N by omega)
  have b := pad_bits N
  have t := pad_fan N
  have r : (Depot.make w (fan N)).time ≤ 100*N*a*a := by
    apply (Depot.make_time _ _).trans
    gcongr
    unfold bits at g b
    unfold a; omega
  have j := tags_time (bits N)
  have l : a ≤ a^2*N := by
    rw [pow_two]
    exact (Nat.le_mul_of_pos_right _ p).trans (Nat.le_mul_of_pos_right _ s)
  simp only [allocate,bind_time,Pulse.join]
  change _ ≤ 200*a^2*N
  change bits N+6 ≤ a at b
  rw [show 100*N*a*a = 100*(a^2*N) from by ring] at r
  rw [Nat.mul_assoc]
  omega

abbrev room (m i N : ℕ) := (Depot.entries (both m i) (fan N)).length

def solver (K : Type) [Field K] [DecidableEq K] (N : ℕ) : Slate.Solver K :=
  fun n => Falcon.solve (bits N+2)

theorem working (K : Type) [Field K] [DecidableEq K] (h : k ≤ N) :
    Slate.Works k (fan N) (solver K N) := by
  intro n _ u
  apply Falcon.solves
  rw [Fintype.card_fin,pow_add]
  have := bits_cover N
  omega

def rig (q : Arithmetic ε) (K : Type) [Field K] [DecidableEq K] (h : Geometry m i N u d₀) :
    Rig (Term m i) (Fin i) K (room m i N) where
  terms := ordinal _
  src := inl (Global.terminal h.vertex_pos i)
  axes := both m i
  ω := Depot.axis (both m i) (fan N)
  mm := q.kernels
  β := fuel q N
  γ := fan N
  R := 2*pad N
  M := d₀.M
  N := N
  a := pad N
  b := bits N
  baseSize := pad N*d₀.M
  correctSize := rfl
  bands := bands (bits N)
  plan := allocate (both m i) N
  solver := solver K N
  seed := q.kernels.thin

end SizePlan

end
end FastLDMI.Global.Cache
