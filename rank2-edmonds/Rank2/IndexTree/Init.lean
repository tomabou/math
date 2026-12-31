import Rank2.IndexTree.Leaf
/-! Initial state for a matrix with all columns suppressed. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Keys
open Matrix Run Code Polynomial Internal Local Finset
variable {n d w u v h b m l r : ℕ} {K I J : Type} [Field K]
    {g : Gauge K} {P Q : ℕ[X]} {z : Fin d → K} [DecidableEq I]

namespace Tree
variable {t t' t₁ t₂ : Tree I} {S U : Finset I} {e : I} {x y : Fin n → K}
    {f : Fin n → Fin n} {X Y : Matrix (Fin n) I K}

variable [DecidableEq K] {A : Wire} {v₀ : A K}

def zeroNode (n : ℕ) : Code A (Node n) :=
  .pair (.tab fun _ => .lit false) (labels _)

def init (n : ℕ) : (t : Tree I) → Code A (t.Bank n)
  | .null | .leaf _ => .pair (zeroNode n) (.flag false)
  | .fork t u => .pair (zeroNode n) (.pair (t.init n) (u.init n))

omit [DecidableEq I] in
theorem zeroNode_ok (hh : 2 ≤ h) (g : Gauge K) (v : A K) (n : ℕ) :
    Cost g (zeroNode n) v (0,monoID) (6*n) h := by
  have hp := Cost.table (fun _ : Fin n => Cost.lit g v false)
  rw [Fintype.card_fin] at hp
  exact (hp.pair (labels_ok _ _ n)).weaken (by omega) (by omega)

theorem init_ok (hh : 2 ≤ h) (g : Gauge K) (v : A K) (n : ℕ) (t : Tree I) :
    ∃ a, Cost g (t.init n) v a (t.count*(6*n+1)) h ∧ Sound g h (0 : Matrix (Fin n) I K) t a := by
  have ha := zeroNode_ok hh g v n
  induction t with
  | null | leaf _ =>
    rw [init,count]
    exact ⟨_,(ha.pair (Cost.flag _ _ false)).weaken (by omega) (by omega),stamp_zero hh _⟩
  | fork s t hs ht =>
    obtain ⟨a,ha',hA⟩ := hs
    obtain ⟨b,hb',hB⟩ := ht
    rw [init,count]
    refine ⟨_,(ha.pair (ha'.pair hb')).weaken ?_ (by omega),stamp_zero hh _,hA,hB⟩
    rw [Nat.add_mul,Nat.one_mul,Nat.add_mul]
    omega

end Tree
end Rank2.Keys

