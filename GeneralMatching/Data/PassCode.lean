import GeneralMatching.Data.Pass

/-! 前向き・後ろ向き走査の実行費用。 -/
namespace GM.P
open WM WM.Machine WM.Machine.Code
noncomputable section

variable {Γ α : Type} {f : Γ × Trie.T α × Named → α}

def passBody (p : Code ℝ f) :
    Code ℝ (fun x : (ℕ × Listing × Γ) × Trie.T α × Named =>
      Trie.put x.1.1 x.2.1 (x.2.2.1,f (x.1.2.2,x.2))) :=
  (arg.fst.fst.pair (arg.snd.fst.pair (arg.snd.snd.fst.pair
    ((arg.fst.snd.snd.pair arg.snd).seq p)))).seq Trie.P.store

def forward (p : Code ℝ f) : Code ℝ (fun x : ℕ × Listing × Γ =>
    GM.pass x.1 x.2.1 (fun t a => f (x.2.2,t,a))) :=
  scan arg.snd.fst (atom .empty) (passBody p)

def reversePass (p : Code ℝ f) : Code ℝ (fun x : ℕ × Listing × Γ =>
    GM.pass x.1 x.2.1.reverse (fun t a => f (x.2.2,t,a))) :=
  (backward arg.snd.fst (atom .empty) (passBody p)).castFun (by
    intro x; rw [List.foldr_eq_foldl_reverse]; rfl)

theorem passBody_time (p : Code ℝ f) (n : ℕ) (l : Listing) (x : Γ) (t : Trie.T α) (a : Named) :
    (passBody p).time ((n,l,x),t,a) ≤ p.time (x,t,a)+231*n+150 := by
  have := Trie.P.store_time n t a.1 (f (x,t,a))
  unfold passBody; scalar_time; omega

theorem forward_time (p : Code ℝ f) (n : ℕ) (l : Listing) (x : Γ) (k : ℕ)
    (h : ∀ a ∈ l, ∀ t, p.time (x,t,a) ≤ k) :
    (forward p).time (n,l,x) ≤ (k+231*n+160)*l.length+10 := by
  unfold forward
  apply le_trans (scan_le _ _ _ _ (k+231*n+150) ?_)
  · scalar_time; simp only [Nat.add_mul]; omega
  · intro a ha t
    have := passBody_time p n l x t a
    have := h a ha t
    omega

theorem reverse_time (p : Code ℝ f) (n : ℕ) (l : Listing) (x : Γ) (k c : ℕ)
    (h : ∀ a ∈ l, ∀ t, p.time (x,t,a) ≤ k*a.2.length+c) :
    (reversePass p).time (n,l,x) ≤ (c+231*n+180)*l.length+k*cells l+15 := by
  unfold reversePass; rw [time_castFun]
  apply le_trans (backward_sum _ _ _ _ (fun a => a.2.length) k (c+231*n+150) ?_)
  · scalar_time; simp only [Nat.add_mul,cells]; omega
  · intro a ha t
    have := passBody_time p n l x t a
    have := h a ha t
    dsimp only; omega

end
end GM.P

