import Rank2.IndexQuery.Charge

/-! Navigating fixed pairs only, without copying a subtree. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Keys
open Matrix Run Code Polynomial Internal Local Finset
variable {n d w u v h b m l r : ℕ} {K I J : Type} [Field K]
    {g : Gauge K} {P Q : ℕ[X]} {z : Fin d → K} [DecidableEq I]

namespace Tree
variable {t t' t₁ t₂ : Tree I} {S U : Finset I} {e : I} {x y : Fin n → K}
    {f : Fin n → Fin n} {X Y : Matrix (Fin n) I K}
open Large Large.Flow
variable [DecidableEq K] {u₀ : t.Bank n K} {u₁ : t₁.Bank n K} {u₂ : t₂.Bank n K}
  {i j : Fin n} {c : K} {a₀ : Node n K} {E : Finset I}
variable {A : Wire} {a : A K} {p : Code A (t.Input n)}

theorem check_ok (hs : Sound g h X t u₀) (i j : Fin n)
    (hp : Cost g p a (c,u₀) 0 h) :
    Tests (check t i j p) (height g) a (Aligned X t.keys i j c) 128 (checkH h) := by
  obtain ⟨v,hv,he⟩ := verify_ok hs.top i j (c:=c) hp.low.1
  have h₀ := hp.left.pair hp.right.left
  exact ⟨v,hv,(seq_meets h₀.run he).weaken (by omega) (by unfold checkH;omega)⟩

omit [DecidableEq I] in
theorem nav {p : Code A ((fork t₁ t₂).Input n)}
    {u : (fork t₁ t₂).Bank n K} (hp : Cost g p a (c,u) 0 h) :
    Cost g (subL t₁ t₂ p) a (c,u.2.1) 0 h ∧
    Cost g (subR t₁ t₂ p) a (c,u.2.2) 0 h := by
  have hr : Cost g (.seq (.seq p .snd) .snd : Code A (Both (t₁.Bank n) (t₂.Bank n))) a (u.2.1,u.2.2) 0 h := hp.right.right
  exact ⟨(hp.left.pair hr.left).weaken le_rfl (by omega),
    (hp.left.pair hr.right).weaken le_rfl (by omega)⟩

end Tree
end Rank2.Keys

