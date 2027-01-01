import FastLDMI.Hunt.Main

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Hunt
open Scan Star
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  {D : Data V K} {M : Model D} {s t : State V K} {i j k h : V}
  {q : V → ℤ} {c : ℤ} {C : Finset V}

open Motion Polar

def contacts (m : V → V) (B : Matrix V V K) (q : V → ℤ) (p : ℤ) (f : V → K) :
    Data V K := ⟨m,tight q B,fun i => if q i = p then f i else 0⟩

structure Ready (m : V → V) (B : Matrix V V K) (q : V → ℤ) (p : ℤ) (f : V → K)
    (C : Finset V) : Prop where
  chart : Current m B ∅ q (-p)
  bound : Respects (-q) q B
  source : ∀ i, f i ≠ 0 → p ≤ q i
  range : Range (contacts m B q p f) C

structure Action (m : V → V) (B : Matrix V V K) (q : V → ℤ) (p : ℤ) (f : V → K)
    (C : Finset V) (d : Decision V K) : Prop where
  plan : Plan m B ∅ q (-p) d
  off : ∀ i ∉ C, d.mode i = .off
  fixed : ∀ i ∉ C, d.group i = i
  vanishes : ∀ i, d.down m i ∨ d.mode i = .off →
    (contacts m B q p f).c ⬝ᵥ d.column i = 0

variable {m : V → V} {B : Matrix V V K} {p : ℤ} {f : V → K} {d : Decision V K}

namespace Ready
variable (u : Ready m B q p f C)
include u

theorem proper : Proper (contacts m B q p f) :=
  ⟨u.chart.fix,tight_alt u.chart.alt q⟩

theorem priced : Priced (contacts m B q p f) q (-p) := by
  refine ⟨u.chart.parity,?_,?_⟩
  · intro i n; rw [neg_neg]
    by_contra h; exact n (if_neg h)
  · intro i j n
    have e := lead_weight (show lead (-q) q B i j ≠ 0 from n)
    rw [Pi.neg_apply] at e; omega

theorem action (z : Code.Solved u.proper.model C q (-p) d) : Action m B q p f C d := by
  obtain ⟨s,y,x,rfl⟩ := z
  have a : s.Closed u.proper.model := ⟨y.valid,x⟩
  refine ⟨⟨u.chart,u.bound,Code.shape y.valid,y.stable,⟨y.grade.live,?_⟩,Code.clear a,?_⟩,
    y.scope,fun _ r => u.range.outside y.valid y.scope r,Code.vanish a⟩
  · exact fun _ n => y.grade.normal u.priced y.valid n
  · intro i f h
    exact a.power u.proper f h _ (fun _ => rfl)

theorem run (v : Axis V) (seed : V) {o : V → V → Pulse K}
    (z : Code.Reads (contacts m B q p f) o) :
    (search v C m o (contacts m B q p f).c seed).Ensures (Action m B q p f C)
      (70000*(v.len+1+Code.pairs m C)) :=
  (search_spec v seed u.range u.priced z u.proper.facts).post fun _ t => u.action t
end Ready

namespace Action
variable (a : Action m B q p f C d)
include a

theorem mono (n : d.column j i ≠ 0) : q i = q j :=
  a.plan.graded.entry (by rw [Decision.entry]; exact n)

theorem threshold (v : V → K) (z : ∀ i, v i ≠ 0 → p ≤ q i) (n : v ⬝ᵥ d.column j ≠ 0) :
    p ≤ q j := by
  by_contra e
  apply n
  apply sum_eq_zero
  intro i _
  by_cases b : d.column j i = 0
  · rw [b,mul_zero]
  have h : v i = 0 := by
    by_contra r; exact e ((z i r).trans_eq (a.mono b))
  rw [h,zero_mul]

theorem active (e : q j = p) (n : f ⬝ᵥ d.column j ≠ 0) : d.step m j = 1 := by
  have b : ¬(d.down m j ∨ d.mode j = .off) := by
    intro x
    apply n
    rw [← a.vanishes j x]
    apply sum_congr rfl
    intro i _
    by_cases z : d.column j i = 0
    · simp [z]
    change f i * _ = (if q i = p then f i else 0) * _
    rw [if_pos ((a.mono z).trans e)]
  rcases d.options m j with y|y|y
  · exact (b (.inl ((d.step_neg m j).mp y))).elim
  · exact (b (.inr ((d.step_zero m j).mp y))).elim
  exact y

theorem source (z : ∀ i, f i ≠ 0 → p ≤ q i) (n : (f ᵥ* d.back) j ≠ 0) :
    p+1 ≤ d.next m q 1 j := by
  have y : f ⬝ᵥ d.column j ≠ 0 := by simpa only [vecMul,dotProduct,Decision.entry] using n
  have v := a.threshold f z y
  rw [Decision.next,one_mul]
  by_cases e : q j = p
  · rw [a.active e y,e]
  rcases d.options m j with b|b|b
  · have g : q j % 2 = -p % 2 := a.plan.graded.live (i:=j) (fun h => by
      have := (d.step_zero m j).mpr h; omega)
    omega
  · omega
  · omega
end Action


end
end FastLDMI.Hunt
