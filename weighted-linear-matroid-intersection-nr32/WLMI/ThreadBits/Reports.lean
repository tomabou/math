import WLMI.ThreadBits.Result

/-! # Regrouping at the dense and factored exits -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace WLMI.ThreadBits
open History Height Height.Flow LV WLMI.Gauss WLMI.Flag WLMI.Skin Model
open Twin (Joint tree)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n r l t a b c u J j k g D m i s d e : ℕ}
    {O : Origin K l r} {P : Policy}

variable {T : Split.Tools K n r l P k J g t b}

theorem ranks_near (B : MM.Product K n n r u) (U : Glass K n a) (F : Families K n J)
    (hh : sizeOK P n J D g) (hk : k ≤ n)
    (hs : 100000*(n+1)^2 + 100*(P.error+P.margin) + u+a+
      (J+1)*planFee n J D ≤ t) (hi : n+n ≤ 2^i) :
    Ranked i (Split.tools (l:=l) (b:=b) B U F hh hk hs).sew := by
  intro x v
  change Ranks i (out (Jet.plain ((Split.expand B).seq (graftCode U))) x v).2.1
  erw [Flow.plain]
  exact Ranks.graft _ hi

theorem ranks_far {h N : ℕ} (Q : Copanel.Select K n r t) (U : Skin.Kit K n r u)
    (G : Three.Gear n N h j) (H : Survey.Room n m (r+r) k J l) (hk : k ≤ n)
    (hg : sizeOK P n (128*J) D g) (hl : n+n < 2^l) (hi : n+n ≤ 2^i) :
    Ranked i (Survey.equipment Q U G H hk hg hl).sew := by
  intro x v
  change Ranks i (out (Recover.sew U G) x v).2.1
  unfold Recover.sew
  erw [Flow.post]
  exact Ranks.patch _ _ _ hi


theorem ranks_restore (h : Ranked i T.sew) :
    Ranked i (Split.restore T) := by
  intro x v
  unfold Split.restore at v ⊢
  erw [Flow.link,Flow.input]
  exact h _ _

theorem ranks_wClose (h : Ranked i T.sew) (p : Skin.Call K n r l) (q : Skin.Return K n r l) :
    ∀ x v, RightRank i (out (Split.finish T p q) x v) := by
  intro x v
  unfold Split.finish at v ⊢
  rw [Flow.branch]
  split
  · erw [Flow.post,Flow.link]
    exact h _ _
  · erw [Flow.post]
    trivial

theorem ranks_dClose (U : Glass K n t) (P : Policy) (p : Flag.Call K n l)
    (q : Flag.Return K n l) (h : n+n ≤ 2^i) :
    ∀ x v, RightRank i (out (Flag.finish U P p q) x v) := by
  intro x v
  unfold Flag.finish at v ⊢
  rw [Flow.branch]
  split
  · erw [Flow.post]
    exact Ranks.graft _ h
  · erw [Flow.post]
    trivial

end WLMI.ThreadBits
