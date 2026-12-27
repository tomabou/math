import WLMI.ThreadBits.PickLens

/-! # Heights on both masks, including unused columns and arbitrary lens price vectors -/
noncomputable section
namespace WLMI.ThreadBits.Wide
open WLMI.History WLMI.Height WLMI.Gauss WLMI.Skin WLMI.Flag
open WLMI.Twin (tree vec same)
variable {K : Type} [Field K] [DecidableEq K]
variable {n m r t b k a d s c u j l : ℕ} {C : Machine K} {F : MM.Family a a a (a+a+d)}

theorem mask {A : Mat K n r} (h : Table C.g A b) (p : Wt n) (q : Wt r) :
    Table C.g (cut A p q) b := by
  obtain ⟨d,hd,hd',ed⟩ := h
  refine ⟨d,hd,hd',fun i j => ?_⟩
  rw [cut_apply]
  split
  · exact ed i j
  · rw [mul_zero]; exact C.g.zero _

theorem chosenTable {Y : Mat K r n} {M : Sq K r} (h : Table C.g Y b) (hc : Chosen Y M) :
    Table C.g M b := by
  obtain ⟨f,rfl⟩ := hc
  exact h.identity.select f

def trimBits (C : Machine K) (r b : ℕ) :=
  b + b + C.g.loss + r + (r * (b + C.g.loss + r))

theorem held_trim (D : Board K n r) (h : Held C n r b j D) (p : Wt n)
    (q : Price n) (N : Sq K r) (w : Wt r) (hs : Chosen D.Y N) (hn : N.det ≠ 0) :
    Held C n r (trimBits C r b) j (D.trim p q N w) := by
  have hm := chosenTable h.back hs
  have hx := h.front.times hm
  have hy := (hm.inverse hn).times h.back
  rw [Fintype.card_fin] at hx hy
  constructor
  · exact raiseTable (mask hx _ _) (by unfold trimBits; omega)
  · exact raiseTable (mask hy _ _) (by unfold trimBits; omega)
  · exact raiseTable (mask h.spare _ _) (by unfold trimBits; omega)
  · obtain ⟨e,he,he',ee⟩ := h.diagonal
    refine ⟨e,he,he',fun i => ?_⟩
    change C.g.short _ (e * (if Board.bl q i = Board.rd q i then D.beta i else 0))
    split
    · exact ee i
    · rw [mul_zero]; exact C.g.zero _


def boardBits (C : Machine K) (n r b j : ℕ) := max b (panel C n r b j)
def replyBits (C : Machine K) (n r b j : ℕ) := trimBits C r (boardBits C n r b j)

theorem held_shape {T : Kit K (n+m) r t} (ht : Returning C F T)
    {D : Board K (n+m) r} (h : Held C (n+m) r b j D)
    (d : Memo n) (w : Wt (n+m)) (x : ℝ) (v u : Wt m) :
    Held C (n+m) r (trimBits C r b) j (Skin.shape T.lens D d w x v u).1 :=
  held_trim D h _ _ _ _ (ht.selects _ _) (T.lens.ok _ _).regular

theorem held_answer {T : Kit K (n+m) r t} (ht : Returning C F T)
    (i : Fin (n+m)) (q e : ℕ) (z : Skin.Written K n m r l) (v : Vec (Word l) m)
    (ha : PackOK C.g j b z.1.2.1) (hs : Letters C.g (letter z.1.1) j) :
    Held C (n+m) r (replyBits C (n+m) r b j) j (Skin.answer T i q e z v).2.1 :=
  held_shape ht (planWhole i _ z.2.1 _ ha (hs.comp v)).held _ _ _ _ _

theorem held_reply {T : Kit K (n+m) r t} (ht : Returning C F T)
    (i : Fin (n+m)) (q e : ℕ) (z : Height.Test.ReplyW K n m r l)
    (ha : PackOK C.g j b z.1.1.2.1) (hs : Letters C.g (letter z.1.1.1) j)
    {y : Alphabet K l × Panel K (n+m) r}
    (he : Height.Test.replyW T i q e z = some y) :
    y.1 = z.1.1.1 ∧ Held C (n+m) r (replyBits C (n+m) r b j) j y.2.1 := by
  unfold Height.Test.replyW at he
  rw [Height.Test.checked_iff] at he
  rw [← he.2]
  exact ⟨rfl,held_answer ht i q e z.1 z.2 ha hs⟩

end WLMI.ThreadBits.Wide
