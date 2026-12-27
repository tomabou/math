import GeneralMatching.Priority.Patch

/-! 一葉への予約を更新し、n+1 回以内の訂正で根の表まで反映させる。 -/
namespace GM.Priority
open Finset WM Search Owner
noncomputable section
variable {F H : Tree} {G : Network} {K : Cycles} {z a i j k v w e x u n m : ℕ}
  {r : ℕ → ℕ} {p : ℕ → Mark} {S T : Nodes} {q : Tags} {t : Atlas}
  {b : Sheet} {f : Values} {o : Option Bid} {d : Bid} {τ : ℝ}

abbrev Change := ℕ × ℕ × Option Bid
abbrev Work := Sheet × Option Change

def fixOne (n : ℕ) (t : Atlas) (b : Sheet) (c : Change) : Work :=
  let b' := write n b c.1 c.2.1 c.2.2
  (b', (link (pin n t) c.1).elim none (fun w => some (w,c.1,low n b' c.1)))

def fixStep (n : ℕ) (t : Atlas) (c : Work) :=
  c.2.elim c (fixOne n t c.1)

def fixAll (n : ℕ) (t : Atlas) (b : Sheet) (v : ℕ) (o : Option Bid) :=
  ((fixStep n t)^[n+1] (b,some (v,v,o))).1

def revise (n : ℕ) (t : Atlas) (b : Sheet) (v : ℕ) (d : Bid) :=
  fixAll n t b v (best (entry n b v v) (some d))

def reduce (f : Values) (v : ℕ) (d : Bid) := assign f v (best (f v) (some d))

theorem done (n : ℕ) (t : Atlas) (b : Sheet) (m : ℕ) :
    (fixStep n t)^[m] (b,none) = (b,none) :=
  Function.iterate_fixed rfl _

theorem propagated (h : Stamped n F r t) (sm : Peel.Short n F.leaves)
    (patch : Patch n F.leaves (pin n t) f b v u o)
    (bound : F.I.card ≤ 2^m*Owner.mass F (pin n t) v) :
    Sync n F.leaves (pin n t) f ((fixStep n t)^[m+1] (b,some (v,u,o))).1 := by
  change Index F r _ at h
  induction m generalizing v u o b with
  | zero =>
    cases e : link (pin n t) v with
    | none =>
      exact patch.done sm e
    | some w => exact False.elim (Nat.not_lt_zero _ (h.follow patch.leaf bound e).1)
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    cases e : link (pin n t) v with
    | none =>
      simp only [fixStep,Option.elim,fixOne,e]
      exact (congrArg (fun x : Work => Sync n F.leaves (pin n t) f x.1)
        (done n t (write n b v u o) (m+1))).mpr (patch.done sm e)
    | some w =>
      simp only [fixStep,Option.elim,fixOne,e]
      exact ih (patch.next sm e (h.next patch.leaf e).above (h.different patch.leaf e))
        (h.follow patch.leaf bound e).2

theorem Sync.revise (s : Sync n F.leaves (pin n t) f b) (h : Stamped n F r t)
    (sm : Peel.Short n F.I) (hv : v ∈ F.leaves) (d : Bid) :
    Sync n F.leaves (pin n t) (reduce f v d) (Priority.revise n t b v d) := by
  change Index F r _ at h
  have len := sm _ (F.leaves_sub hv)
  rw [Priority.revise,s.own hv len]
  exact propagated h (sm.sub F.leaves_sub) (s.change hv len _) (h.limit hv sm.card)

end
end GM.Priority

