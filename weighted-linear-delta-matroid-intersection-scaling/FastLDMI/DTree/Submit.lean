import FastLDMI.DTree.Blocks

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open Tier Arbor Tier.Traverse Tier.Stream Tier.Service
open MM Arms.Dag
namespace Root
variable {A : LDMI.Mat (Axes T I) K} {c : Tier.Record I} {U t : Finset T}
    {p : T → ℤ} {w : I → ℤ} {P : Tier.Book (Axes T I) K}
    {u₀ : Store (Axes T I) K} {Y : Bin (Axes T I) K} {M : Polar.Change (Axes T I) K}
    {k m : ℕ} {σ : Axes T I ≃ Fin m} {J : Stream.Jobs (Axes T I) K k}
    {policy : Policy} {z : Route.Locus policy J}

variable {x : Ends T} {X : Traverse.State (Axes T I) K}
    {q : Processor K} {d N : ℕ} {R : ℝ} {exec : Inquiry (Axes T I) K}
    {φ : Axes T I → ℕ} {u : Registry (name u₀.m)}

/-! # The deterministic nonempty projection call -/

variable [DecidableEq K]

def submit (q : Processor K) (v : Index (Axes T I)) (u₀ : Store (Axes T I) K)
    (x : Ends T) (h : Axes T I) (X : Traverse.State (Axes T I) K)
    (A : Matrix (Axes T I) (Axes T I) K) (J : Stream.Jobs (Axes T I) K k) :
    Result (Finset (Axes T I)) :=
  let φ := marks v J
  let u := Registry.build v u₀.m id φ.value k
  let e : Inquiry (Axes T I) K := answer q X A φ.value J k le_rfl
  let B := cache v u₀
  let b := frame v x B.value
  let y := pressed q e v u₀ u.value h B.value b.value.1 b.value.2
  ⟨y.value.chosen,φ.cost+u.cost+B.cost+b.cost+y.cost+steps [
    .read,.read,.read,.jump,.read,.read,.read,.read,.read,.read,.read,.jump,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.write,
    .read,.read,.jump,.read,.read,.read,.jump,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.jump,.read,.read,.write]⟩

private theorem submit_bound {i u a b y l r n k : ℕ} (s : k ≤ n)
    (f : i ≤ 8+(11+26*k)*n) (p : u ≤ 200*(l+1)*(n+1))
    (t : a ≤ 60*(n+1)^2) (e : b ≤ 522+74*n)
    (h : 1 ≤ R) (z : ((y+extras l n 0 : ℕ):ℝ) ≤ R*r) :
    ((i+u+a+b+y+53:ℕ):ℝ) ≤ R*((r+1000*(n+1)^2:ℕ):ℝ) := by
  have c : i+u+a+b+y+53 ≤ y+extras l n 0+1000*(n+1)^2 := by
    unfold extras
    have f' : i ≤ 50*(n+1)^2 := by nlinarith only [f,Nat.zero_le n,Nat.mul_le_mul_right n s]
    have e' : b+53 ≤ 600*(n+1)^2 := by nlinarith only [e,Nat.zero_le n]
    have p' : u ≤ 1000*(l+1)*(n+1) := by exact p.trans (by gcongr; decide)
    omega
  refine (Nat.cast_le.mpr c).trans ?_
  rw [Nat.cast_add,Nat.cast_add (m:=r),mul_add]
  exact add_le_add z (le_mul_of_one_le_left (by positivity) h)

set_option maxHeartbeats 600000 in
theorem submit_ok (s : Seat A c U p w P u₀.toBed M)
    (eng : Engine K q N d R) (n : Fintype.card (Axes T I) ≤ N) (ok : admissible s x)
    (a : z.stage k = beginFrom u₀ Y) (l : k ≤ Fintype.card (Axes T I))
    (v : Index (Axes T I)) (h : Axes T I) (σ : Axes T I ≃ Fin m)
    (c : z.contact = Route.roots (z.stage 0)) :
    let y := submit q v u₀ x h (z.stage 0) z.contact J
    let n := Fintype.card (Axes T I)
    Ticket z σ u₀ Y x y.value ∧
    (y.cost:ℝ) ≤ R * ((allowance d n y.value.card (portion volume J k id)
        (portion area J k id) + 1000*(n+1)^2:ℕ):ℝ) := by
  obtain ⟨f,fx⟩ := marks_ok v J
  obtain ⟨t,k₀,m⟩ := directory s v a f
  obtain ⟨p,b⟩ := pressed_ok s eng n ok a l v h t k₀ m (answer_ok eng n f c σ le_rfl)
  obtain ⟨c₁,c₂⟩ := cache_ok v u₀
  obtain ⟨d₁,d₂⟩ := frame_ok v x (tight u₀.q u₀.B)
  rw [v.length] at c₂ d₂
  have g := Registry.build_work v u₀.m id h f le_rfl
  dsimp only [submit]
  rw [c₁,d₁]
  exact ⟨p,submit_bound (k:=k) (l:=small (name u₀.m)) l fx g c₂ d₂ eng.large b⟩

end Root

end
end FastLDMI.DTree
