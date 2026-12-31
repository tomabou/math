import Rank2.OnlineExtension.Products

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineExtension.Span
open Online
open UniformDense (Post)
variable {d m n p e q a b c i j k u v r w N : ℕ}
variable {K : Type} [Field K] {x y z : K} {B : List (K × K)}

namespace Pool
variable [Fact p.Prime] [DecidableEq K]

/-- Stop at a sufficient alphabet or a complete pass with no new
generator. The explicit fuel d is loose but needs no logarithm to
initialize. In fact at most one pass per retained generator is made. -/
def settle : ℕ → Pool K p d → Run (Pool K p d)
  | 0,s => .step s 12
  | k+1,s =>
    if d ≤ s.card then .step s 16
    else chain (pairs s.cols s) fun t =>
      if t.count = s.count then .step t 12 else settle k t

theorem settle_ok (hp : p < d) (k : ℕ) (s : Pool K p d) :
    Post (settle k s) ((k+1)*(256*limit d^4+64)) 0
      (fun t => Grows s t ∧ (s.count+k ≤ t.count ∨ (t.card < d → Closed p t.cols))) := by
  induction k generalizing s with
  | zero =>
    exact ⟨⟨s.refl,Or.inl le_rfl⟩,by simp only [settle,Run.step];omega,le_rfl⟩
  | succ k ih =>
    rw [settle]
    split
    · rename_i hd
      exact ⟨⟨s.refl,Or.inr fun hg => (not_lt_of_ge hd hg).elim⟩,
        by simp only [Run.step,Nat.succ_mul (k+1)];omega,le_rfl⟩
    · have hu := pairs_ok hp s
      let t := (pairs s.cols s).val
      have hw := hu.work
      simp only [chain]
      by_cases he : t.count = s.count
      · rw [ite_eq_left he]
        have hs : s=t := hu.val.1.count.resolve_right (by rw [←he];exact lt_irrefl _)
        have hx : t.card < d → Closed p t.cols := by
          intro ht i hi j hj
          rw [←hs] at hi hj
          exact hu.val.2 i hi j hj ht
        exact ⟨⟨hu.val.1,Or.inr hx⟩,
          by simp only [Run.step,Nat.succ_mul (k+1)];omega,max_le hu.peak le_rfl⟩
      · rw [ite_eq_right he]
        have hs : s.count < t.count :=
          hu.val.1.count.resolve_left (fun e => he (congrArg Pool.count e.symm))
        have ht := ih t
        refine ⟨⟨hu.val.1.trans ht.val.1,ht.val.2.imp_left ?_⟩,?_,max_le hu.peak ht.peak⟩
        · exact fun h => (show s.count+(k+1) ≤ t.count+k by omega).trans h
        · change _ + (settle k t).work + _ ≤ _
          have hv := ht.work
          rw [Nat.succ_mul (k+1)]
          omega

def process (p d : ℕ) [Fact p.Prime] (B : Buf m K) :=
  chain (gather p d B) (settle d)

theorem process_ok (hp : p < d) (B : Buf m K) :
    Post (process p d B) (8192*(d+m^2)*limit d^4) 0
      (fun s => s.seen B ∧ (s.card < d → Closed p s.cols)) := by
  have ha := gather_ok hp B
  have ht := settle_ok hp d (gather p d B).val
  refine ⟨⟨ht.val.1.seen ha.val,fun hs => ?_⟩,?_,max_le ha.peak ht.peak⟩
  · rcases ht.val.2 with he|he
    · have h := (settle d (gather p d B).val).val.count_le
      change (settle d (gather p d B).val).val.card < d at hs
      omega
    exact he hs
  · simp only [process,chain]
    refine (Nat.add_le_add_right (Nat.add_le_add ha.work ht.work) 16).trans ?_
    have h₁ : 1 ≤ limit d := by unfold limit;omega
    have h₂ := Nat.pow_le_pow_right h₁ (show 2 ≤ 4 by decide)
    have h₃ := Nat.pow_le_pow_right h₁ (show 0 ≤ 4 by decide)
    rw [pow_zero] at h₃
    have hd := Nat.mul_le_mul_right (limit d^4) (show 1 ≤ d by omega)
    have hm := Nat.mul_le_mul_left d h₃
    have hx := Nat.mul_le_mul_left (m^2) h₂
    unfold area
    ring_nf at hd hm hx ⊢
    omega

end Pool

end Rank2.OnlineExtension.Span
