import WLMI.ThreadBits.Reach

/-! # The board test evaluates only one extra scalar product, by a zero or one -/
noncomputable section
namespace WLMI.ThreadBits.Wide
open WLMI.History WLMI.Height WLMI.Gauss WLMI.Skin WLMI.Flag
open WLMI.Twin (tree vec same)
variable {K : Type} [Field K] [DecidableEq K]
variable {n m r t b k a d s c u j l : ℕ} {C : Machine K} {F : MM.Family a a a (a+a+d)}

theorem allCheck {x : V} {q : Twin.Tree}
    (h : ∀ i : Fin n, C.safe k q (.prod x (.nat i.val))) :
    C.safe k (.fold n (.atom .yes)
      (.branch (.seq (.pair (.atom .fst) (.seq (.atom .snd) (.atom .fst))) q)
        (.seq (.atom .snd) (.atom .snd)) (.atom .no))) x := by
  apply C.fold_all (C.free rfl); intro i y
  apply C.branch _ (C.free rfl) (C.free rfl)
  apply C.seq (C.free rfl)
  simp only [C.out_pair,C.out_seq,C.out_fst,C.out_snd,Twin.Value.fst,Twin.Value.snd]
  exact h i

theorem indicator {x : V} {q : Twin.Tree} :
    C.small 1 (C.out (.branch q (.atom .kone) (.atom .kzero)) x) := by
  rw [C.out_branch]
  split
  · rw [C.one]; exact C.literal ⟨1,by decide,by simp⟩
  · rw [C.zero]; exact C.literal ⟨0,by decide,by simp⟩

theorem spots (C : Machine K) (n r : ℕ) (x : V) :
    C.safe 1 (tree (Height.Test.spotsCode (K:=K) (n:=n) (r:=r)).program) x := by
  apply allCheck; intro i
  apply C.branch (C.free rfl) _ (C.free rfl)
  apply allCheck; intro j
  apply C.branch _ (C.free rfl) (C.free rfl)
  apply C.seq _ (C.free rfl)
  apply C.seq _ (C.free rfl)
  apply C.pair (C.free rfl)
  apply C.times_right (C.free rfl) (C.free rfl)
  apply indicator

abbrev trimIn (C : Machine K) (n r : ℕ) := Twin.pair (board C n r)
  (Twin.pair (Shape.wt n) (Twin.pair (Shape.price n) (result C r)))

theorem inspect {T : Kit K n r t} (ht : Returning C F T) (z : TrimIn K n r)
    (hx : Table C.g z.1.X b) (hk : Product.fee C F.rule (r+r) b ≤ k) (hl : 1 ≤ k) :
    C.safe k (tree (Height.Test.checkCode T).program) ((trimIn C n r).repr z) := by
  apply C.branch _ _ (C.free rfl)
  · apply C.branch (C.free rfl) _ (C.free rfl)
    exact C.seq (C.free rfl) (C.mono (spots C n r _) hl)
  · apply C.seq _ (C.free rfl)
    apply C.pair _ (C.free rfl)
    apply Runs.use (.prod (C.matrix z.1.X) (C.matrix z.2.2.2.1))
    · apply Runs.plain; rfl; threadOut C
      rfl
    · exact C.mono (ht.one.front _ _ hx) hk

end WLMI.ThreadBits.Wide
