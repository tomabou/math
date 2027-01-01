import FastLDMI.TS2.Refill.Query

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

open Recursive Oracle
variable {P : Strip.Rig (Fin m) (Labels m)}
    {A : Matrix (Fin m) (Fin m) K} {g : Fin m → K}

def source (ρ : Fin l → V) (π : V → Fin m) (k : Fin m) := do
  let o ← Pulse.restrict l 0
  Pulse.cases o (fun _ => ref k) fun j => do
    let a ← read ρ j
    read π a

theorem source_val (ρ : Fin l → V) (π : V → Fin m) (k : Fin m) (h : 0 < l) :
    (source ρ π k).val = π (ρ ⟨0,h⟩) := by
  rw [source,bind_val,Pulse.restrict_val,dif_pos h];rfl

theorem source_time (ρ : Fin l → V) (π : V → Fin m) (k : Fin m) :
    (source ρ π k).time ≤ 18 := by
  simp only [source,bind_time,Pulse.restrict_time,Pulse.restrict_val,Pulse.cases]
  split <;> exact Nat.le_of_ble_eq_true rfl

def answer (P : Strip.Rig (Fin m) (Labels m)) (ρ : Fin l → V) (π : V → Fin m) (k : Fin m)
    (Y : Record (Fin m) K) (t : Fin m → Fin m) (A : Matrix (Fin m) (Fin m) K)
    (g : Fin m → K) (v : Fin m → ℕ) := do
  let q ← source ρ π k
  let D ← star P.d Y v q
  let G ← find P t A g D
  let X ← normalize P.d (Matrix.of G)
  Pulse.join D X

structure Tail (s : Slots V) (h : V) (R : Finset V) (w : V → ℕ)
    (B : Matrix V V K) (f : V → K) (e : Fin m → V) (π : V → Fin m)
    (D : Finset (Fin m)) (X : Matrix (Fin m) (Fin m) K) : Prop where
  top : ∀ p ∉ Core s h R, Top s h w B f (D.image e)
  signal : ∀ p ∉ Core s h R, Tips B (room s h (D.image e)) f R (lifted e π X)

theorem answer_ok (u : Strip.Limit P K N C) (r : Reduced s h R w B f β e π t k Y)
    (v : t.Total (B.submatrix e e) (f ∘ e)) {ρ : Fin l → V} (j : univ.image ρ = R) :
    let z := answer P ρ π k Y t.hub (B.submatrix e e) (f ∘ e) (w ∘ e)
    Tail s h R w B f e π z.val.1 z.val.2 ∧ z.time ≤ (Strip.rate C P.l+530)*N^2*P.T := by
  let D := (star P.d Y (w ∘ e) (source ρ π k).val).val
  obtain ⟨g,b⟩ := find_ok u v D
  let G := Matrix.of (find P t.hub (B.submatrix e e) (f ∘ e) D).val
  have d (p) (m : p ∉ Core s h R) : Top s h w B f (D.image e) := by
    obtain ⟨x,n⟩ := r.live p m
    rw [←j] at n
    obtain ⟨i,_,_⟩ := mem_image.mp n
    have k₀ : 0 < l := (Nat.zero_le _).trans_lt i.isLt
    unfold D
    rw [source_val ρ π k k₀]
    exact r.output _ (j ▸ mem_image_of_mem ρ (mem_univ _)) m
  simp only [answer,bind_time,bind_val,Pulse.join,normalize_val]
  refine ⟨⟨d,fun i y => tips r.toSkeleton r.scope r.inv (d i y) g⟩,?_⟩
  have y := source_time ρ π k
  have a := star_time P.d Y (w ∘ e) (source ρ π k).val
  have x := normalize_time P.d G
  have n := u.positive
  have c := Nat.le_mul_of_pos_right (N^2) u.pos
  have w : N ≤ N^2 := by rw [sq];exact Nat.le_mul_of_pos_right _ n
  have h₀ : m ≤ N := by simpa using (Strip.dimension P.δ).le.trans u.rows
  unfold G at x
  unfold D at x b
  linarith [Nat.mul_le_mul h₀ h₀]

end Refill

end
end FastLDMI.TS2
