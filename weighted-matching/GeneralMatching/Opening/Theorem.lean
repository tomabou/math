import GeneralMatching.Opening.Code

/-! 価格がゼロになった内側の根を展開する一遷移の正当性と費用。 -/
namespace GM.Opening
open Finset WM Search Owner Alarm Visit Walk
noncomputable section

theorem reveal_spec {E : Walk.Context} {X : Walk.State} {M : Walk.World}
    {G : Network} {d z : ℕ} (u : Walk.Resources E G) (h : Walk.Good E G d X M)
    (o : Search.Unfold M.F M.y z) (inner : Search.Inner M.s z) :
    let D := reveal (E,X,z)
    ∃ N S, Walk.Shifted E G d X M D N S ∧
      P.reveal.time (E,X,z) ≤ 1000000*square E.1.1*Walk.price D G S := by
  obtain ⟨N,S,change⟩ := reveal_ok u h o inner
  refine ⟨N,S,change,(P.reveal_time E X z).trans ?_⟩
  apply Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide : 12000 ≤ 1000000))
  unfold Walk.price
  rw [reveal_count]; omega

end
end GM.Opening

