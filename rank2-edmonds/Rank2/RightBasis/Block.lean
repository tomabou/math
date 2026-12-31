import Rank2.RightBasis.Keep

/-! Extend the current basis by a complete block of new labels, in
decreasing order. At this stage the rows need not be independent. -/
set_option autoImplicit false
namespace Rank2.RightBasis
open Run
variable {n p m k t q : ℕ} {K : Type} [Field K] {a : Data n p m K} {u : Book m}

def receive (u : Book m) (k : ℕ) (hk : k ≤ m) : (t : ℕ) → t ≤ k → Run (Book m)
  | 0, _ => .step u 2
  | t+1, ht =>
    (receive u k hk t (Nat.le_of_succ_le ht)).bind fun v =>
      (Run.step (⟨k-(t+1),by omega⟩ : Fin m) 8).bind fun i => extend v i

theorem receive_ok (hu : Loose a u k) (hk : k ≤ m) (ht : t ≤ k) (hq : u.count+t ≤ q) :
    ∃ y, Meets (receive u k hk t ht) y (2+t*retainCost q) 0 ∧
      Loose a y (k-t) ∧ y.count = u.count+t := by
  induction t with
  | zero =>
    exact ⟨u,⟨rfl,by rw [Nat.zero_mul];exact le_rfl,le_rfl⟩,hu,rfl⟩
  | succ t ih =>
    obtain ⟨v,hv,hs,he⟩ := ih (by omega) (by omega)
    let i : Fin m := ⟨k-(t+1),by omega⟩
    have ht' : k - t = i.val + 1 := by dsimp only [i];omega
    rw [ht'] at hs
    have hi : Meets (Run.step i 8) i 8 0 := ⟨rfl,le_rfl,le_rfl⟩
    refine ⟨v.put i,?_,hs.push,by dsimp only [Book.put];omega⟩
    rw [receive]
    exact (hv.bind (hi.bind (extend_ok v i))).weaken (by rw [Nat.succ_mul];unfold retainCost;omega)
      le_rfl

def groupCap (n p : ℕ) := 2*boundDim n p
def groupCost (n p : ℕ) := 2 + boundDim n p*retainCost (groupCap n p)

theorem grouped (hu : Ready a u k) (hk : k ≤ m) :
    ∃ y, Meets (receive u k hk (min k (boundDim n p)) (min_le_left ..)) y
        (groupCost n p) 0 ∧
    Loose a y (k-boundDim n p) ∧ y.count ≤ groupCap n p := by
  have hq : u.count + min k (boundDim n p) ≤ groupCap n p := by
    have := hu.size
    unfold groupCap boundDim
    omega
  obtain ⟨y,h,hv,hy⟩ := receive_ok hu.toLoose hk (min_le_left ..) hq
  rw [show k - min k (boundDim n p) = k - boundDim n p by omega] at hv
  exact ⟨y,h.weaken (Nat.add_le_add_left (Nat.mul_le_mul_right _ (min_le_right ..)) _) le_rfl,
    hv,hy.trans_le hq⟩

end Rank2.RightBasis
