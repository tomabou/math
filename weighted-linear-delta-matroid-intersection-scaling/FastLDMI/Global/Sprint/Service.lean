import FastLDMI.Global.Sprint.Machine

/-! # Delivering HighMove on arbitrary public dimensions -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Global.Sprint
open Numeric Distance Arbor Tier Polar Gliding Gliding.Canopy
noncomputable section
variable {T W I V K : Type} [Field K] [Fintype T] [Fintype I] [Fintype V]
  [DecidableEq T] [DecidableEq W] [DecidableEq I] [DecidableEq V]
  {B : Numeric.Tree T W} {P : Finset W} {S : Chart T I K}
  {U U' : Store (Axes T I) K} {D : MatrixD (Axes T I) W}
  {A G L : Square T I K} {x y : Store V K} {p : Motion.Decision V K}
  {m N n d j : ℕ} {k : ℤ} {R : V → Prop}
  {X Y H C : Matrix V V K} {M : Polar.Change V K} {Q : Arbor.Input V K}
  {a : Axis W} {v : Axis V} {ε γ : ℝ} {β : MM.Bank}

variable {data : LDMI.Check.Data T I} {y₀ : Face T I K} {A₀ : Mat (Axes T I) K}
    {δ : W → ℕ} {α : I → ℤ} {l : List W}

def price (γ ε : ℝ) (N : ℕ) := 80000*Gliding.Weak.fare γ ε N + 35000000

theorem time (γ ε : ℝ) (p : 0 < N) (h : N ≤ m^2) :
    65 + allowance γ ε N + 2000*N^2 ≤ price γ ε N*N*m*m := by
  have a := Nat.pow_le_pow_left (show N+1 ≤ 2*N by omega) 2
  rw [mul_pow] at a
  have r := Nat.mul_le_mul_left (20000*Gliding.Weak.fare γ ε N+8500000) a
  have b := Nat.le_self_pow (by decide : 2 ≠ 0) N
  rw [sq] at h
  have q : N^2 ≤ N*m*m := by rw [sq, Nat.mul_assoc];exact Nat.mul_le_mul_left _ h
  refine Nat.le_trans ?_ (show price γ ε N*N^2 ≤ price γ ε N*N*m*m from
    (Nat.mul_le_mul_left _ q).trans_eq (by ring))
  unfold allowance price
  nlinarith

theorem setup (h : Numeric.Valid A₀ α B y₀) (b : Base B D y₀ U) :
    SetUp B y₀.chart D U := by
  obtain ⟨L,g⟩ := b.ordinary.forest
  exact ⟨⟨L,twice_shape h.shape,h.origin.1,b.grid,g,b.located⟩,b.ordinary.sign⟩

theorem unit (k : B.Width S P false (B.limit (some 1) l) δ) :
    δ = duration P 1 ∧ ∀ i ∈ P, ∀ g, B.AtGap S i g → 2 ≤ g := by
  constructor
  · funext i
    by_cases z : i ∈ P
    · have := k.pos _ z
      have b := k.bound_cap z rfl
      rw [duration,if_pos z];omega
    rw [duration,if_neg z,k.off _ z]
  intro i e g q
  have := k.pos _ e
  have := k.safe _ e _ q
  omega

variable [DecidableEq K]

theorem serves (t : Axis T) (a : Axis W) (v : Axis (Axes T I)) (i : T)
    (f : Flight.Fleet β ε γ) (u : 0 < v.len) (r : v.len ≤ N)
    (c : a.len ≤ 2*N) (b : N ≤ data.M^2) (all : ∀ w, w ∈ l) :
    HighMove.Certified (hardware (K:=K) t a v i β) data l N (price γ ε N) := by
  refine ⟨deterministic t a v i β,?_⟩
  intro A₀ α B D y U G P δ h _ z table query width
  obtain ⟨_,_,_,j,_⟩ := query.chosen
  obtain ⟨e,s⟩ := unit width
  obtain ⟨⟨ready,sub⟩,w⟩ := motion f u r t a i (setup h z) table z.clipped e
    (width.legal all j.independent) s data.M
  have p : 0 < N := u.trans_le r
  have b₀ := Sweep.doubled_time a v i δ D h.shape p c r
  let q := run t a v β (work B U G y.chart.live P)
  let o := Sweep.doubled a v B i δ D
  let arg := request B D U G y α P δ
  obtain ⟨safe,avail⟩ := Ready.base (y₀:=y.raise (B.prices δ)) ready
  refine ⟨q.val.1,o.val,q.val.2,⟨(execute t a v i β arg).time,⟨?_,rfl⟩,?_⟩,
    safe,avail,sub⟩
  · exact (execute_val (α:=α) t a v i β).symm
  unfold arg
  rw [execute_time]
  exact (Nat.add_le_add (Nat.add_le_add_left w _) b₀).trans (time γ ε p b)

end
end FastLDMI.Global.Sprint
