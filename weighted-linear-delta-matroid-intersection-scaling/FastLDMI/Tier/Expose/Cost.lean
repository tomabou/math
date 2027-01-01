import FastLDMI.Tier.Expose.Input

/-! # No packet charges for this opening call -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Expose
open Polar Bundle Arbor Motion Port Sectional Traverse
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
  {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
  {X A B : Matrix V V K} {x y : Traverse.State V K} {c d : V → Prop} {h i j : V}
  {q : V → ℤ} {e : U → V} {C D J : Finset V}
  {m n a b s R : ℕ} {δ l : ℤ} {s₀ : Traverse.Entry V K}
  {v : Axis V} {u : Store V K} {z : Traverse.View V K} {f : V → K}
  {c₀ : V → Twig V K} {u₀ : Bed V K} {es : List (Traverse.Entry V K)}
  {g k τ : V → V} {T : Balance.Agenda V} {ξ : WeakPrice.Base V K}


open Numeric.Dispatch

theorem reach (V : Type) [Fintype V] (s : ℕ) :
    Stream.Reach V (policy s) s := by
  refine .inr ⟨s,rfl,?_⟩
  change max 0 (s:ℤ) + (0:ℕ) ≤ (s:ℤ)
  omega

theorem depth_rate (t : s ≤ R*s) : Service.depth s ≤ 2*Numeric.Dispatch.root (R*s) := by
  have k := Nat.sqrt_le_self (Numeric.Dispatch.root s)
  have h := Nat.sqrt_le_sqrt t
  unfold Service.depth Numeric.Dispatch.root
  unfold Numeric.Dispatch.root at k
  omega

variable {ε S T₀ B₀ C₀ : ℝ} {g₀ : MM.Kernels} {γ d₀ : ℕ}

theorem charge (m₀ : Service.Size v.len n m d₀) (c₀ : Service.Currency B₀ C₀ ε n γ)
    (e : s ≤ R*s) (h : R*s ≤ m) (w : a ≤ v.len) :
    8 + Stream.openingPrice C₀ ε v.len a (Service.depth s) m 0 0 ≤
      Balance.issueFee (120016*γ) n R s := by
  have k := m₀.short (H:=s) (by omega)
  have d := Service.opening c₀ k w (R:=0) le_rfl 0
  have u := Service.one c₀ k 0 0
  have p := depth_rate e
  have t : Service.units γ n m (Service.depth s) 0 0 ≤
      2*γ*(n+1)^2*Numeric.Dispatch.root (R*s) := by
    simp only [Service.units,mul_zero,add_zero]
    convert Nat.mul_le_mul_left γ (Nat.mul_le_mul
      (Nat.pow_le_pow_left (show n ≤ n+1 by omega) 2) p) using 1
    ring
  unfold Balance.issueFee
  linarith

structure OpenedAt (m s R : ℕ) (P Q : Book V K) (Y : Bin V K)
    (u : Store V K) (L : Polar.Change V K) (D J : Finset V)
    (v : Axis V) (w : Traverse.State V K × Stream.Report V K v.len) : Prop where
  output : ∃ a b, Stream.Output v (policy s) u Y a b w.1 w.2 a b
  path : ∃ M, Path s P w.1 M w.2.tape (beginFrom u Y) L ∧
    Tiny.Roots m ((↑(R*s):ℤ)-s) P Q Y (blank w.1) M D J

variable [DecidableEq K]

theorem covered (m₀ : Service.Size v.len n m d₀) (c₀ : Service.Currency B₀ C₀ ε n γ)
    (c : MM.Realizes g₀ ε S T₀ B₀ C₀) (e : s ≤ R*s) (r : Tiny.Quote m s R P Q Y u L D J) :
    (uncover v g₀ s Y u).Ensures (OpenedAt m s R P Q Y u L D J v)
      (Balance.issueFee (120016*γ) n R s) := by
  obtain ⟨a,b,p⟩ := r.account
  have t := r.height
  have g := m₀.thin c (H:=s) (by omega)
  obtain ⟨i,j,w,k⟩ := Stream.expand_spec v (policy_in s) r.cache (thinning p) (reach _ s)
    g.opening
  obtain ⟨M,y,z⟩ := extract w.walk (by exact_mod_cast e) (layer r)
  obtain ⟨rfl,rfl⟩ := y.unchanged w.walk
  constructor
  · rw [uncover_val]
    exact ⟨⟨_,_,w⟩,_,y,z.roots w.walk.bottom.1 w.walk.bottom.2 m₀.high p r.increase r.changes⟩
  rw [uncover_time,add_comm]
  rw [Nat.sub_self,Nat.sub_self] at k
  refine (Nat.add_le_add_left k _).trans (charge m₀ c₀ e t ?_)
  exact y.steps.trans v.length_eq.symm.le
end
end FastLDMI.Tier.Expose
