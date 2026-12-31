import Rank2.RightBasis.Reduce

/-! The loop charges one whole elimination for the last, possibly
short, block. Its fuel is an ordinary decreasing natural number. -/
set_option autoImplicit false
namespace Rank2.RightBasis
open Pencil UniformMM Run
variable {n p m k C b : ℕ} {K : Type} [Field K] {g : Gauge K}
    {a : Data n p m K} {B : Config} {u : Book m} {D s : ℝ} [DecidableEq K]

def pass (B : Config) (h : K → ℕ) (a : Data n p m K) (k : ℕ) (hk : k ≤ m) (u : Book m) :
    Run (Book m) :=
  (receive u k hk (min k (boundDim n p)) (min_le_left ..)).bind (reduce B h a)

theorem pass_ok (hmm : UniformMM.Solves B C 1 1 1 s) (he : UniformElim.Solves B C D s)
    (hs : 2 ≤ s) (ha : InputBound g b a) (hu : Ready a u k) (hk : k ≤ m) :
    ∃ v, Meets (pass B (height g) a k hk u) v (groupCost n p + groupFee D s n p)
        (groupPeak C n p b) ∧ Ready a v (k-boundDim n p) := by
  obtain ⟨y,hy,hl,hc⟩ := grouped hu hk
  obtain ⟨v,hv,hz⟩ := reduce_ok hmm he hs ha hl hc
  exact ⟨v,(hy.bind (f:=reduce B (height g) a) hv).weaken le_rfl (by simp),hz⟩

def loop (B : Config) (h : K → ℕ) (a : Data n p m K) :
    ℕ → (k : ℕ) → k ≤ m → Book m → Run (Book m)
  | 0,_,_,u => .step u 2
  | t+1,k,hk,u =>
    if k=0 then .step u 2 else
    (Run.step () 14).bind fun _ =>
    (pass B h a k hk u).bind (loop B h a t (k-boundDim n p) ((Nat.sub_le ..).trans hk))

noncomputable def blockFee (D s : ℝ) (n p : ℕ) := 14 + groupCost n p + groupFee D s n p

theorem loop_ok (hmm : UniformMM.Solves B C 1 1 1 s) (he : UniformElim.Solves B C D s)
    (hs : 2 ≤ s) (ha : InputBound g b a) (hu : Ready a u k) (hk : k ≤ m)
    {t : ℕ} (ht : k ≤ t) :
    ∃ v l, Meets (loop B (height g) a t k hk u) v (l*blockFee D s n p+2)
        (groupPeak C n p b) ∧ (k=0 → l=0) ∧ l*boundDim n p ≤ k+boundDim n p ∧ Ready a v 0 := by
  induction t generalizing k u with
  | zero =>
    obtain rfl : k=0 := by omega
    refine ⟨u,0,⟨rfl,?_,Nat.zero_le _⟩,fun _ => rfl,by simp,hu⟩
    simp [loop,Run.step]
  | succ t ih =>
    by_cases h : k=0
    · subst k
      rw [loop,ite_eq_left rfl]
      refine ⟨u,0,⟨rfl,?_,Nat.zero_le _⟩,fun _ => rfl,by simp,hu⟩
      simp [Run.step]

    have hq : 0 < boundDim n p := Nat.succ_pos _
    obtain ⟨v,hv,hx⟩ := pass_ok hmm he hs ha hu hk
    obtain ⟨z,l,hz,hl,hl',hy⟩ := ih hx ((Nat.sub_le ..).trans hk) (by omega)
    refine ⟨z,l+1,?_,fun hh => (h hh).elim,?_,hy⟩
    · have hi : Meets (Run.step () 14) () 14 0 := ⟨rfl,le_rfl,le_rfl⟩
      have hj := hv.bind (f:=loop B (height g) a t (k-boundDim n p) ((Nat.sub_le ..).trans hk)) hz
      rw [loop,ite_eq_right h]
      exact (hi.bind (f:=fun _ => (pass B (height g) a k hk u).bind
        (loop B (height g) a t (k-boundDim n p) ((Nat.sub_le ..).trans hk))) hj).weaken
        (by rw [Nat.succ_mul];unfold blockFee;omega) (by simp)
    · rw [Nat.succ_mul]
      by_cases hc : k ≤ boundDim n p
      · rw [hl (by omega),Nat.zero_mul]
        omega
      omega

def batches (B : Config) (h : K → ℕ) (a : Data n p m K) : Run (Book m) :=
  (Run.step (Book.empty m) 3).bind (loop B h a m m le_rfl)

theorem batches_ok (hmm : UniformMM.Solves B C 1 1 1 s) (he : UniformElim.Solves B C D s)
    (hs : 2 ≤ s) (ha : InputBound g b a) :
    let r := batches B (height g) a
    Ready a r.val 0 ∧ r.peak ≤ groupPeak C n p b ∧
      ∃ l, l*boundDim n p ≤ m+boundDim n p ∧ r.work ≤ l*blockFee D s n p+5 := by
  obtain ⟨v,l,⟨h,hw,hb⟩,_,hl,hv⟩ := loop_ok hmm he hs ha (Ready.empty a) le_rfl le_rfl
  have he' : (batches B (height g) a).val = v := h
  exact ⟨he'.symm ▸ hv,max_le (Nat.zero_le _) hb,l,hl,
    (Nat.add_le_add_left hw 3).trans (by omega)⟩

end Rank2.RightBasis

