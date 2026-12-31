import Rank2.Index.Gate

/-! A fixed binary partition of the column addresses. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Keys
open Matrix Run Code Polynomial Internal Local Finset
variable {n d w u v h b m l r : ℕ} {K I J : Type} [Field K]
    {g : Gauge K} {P Q : ℕ[X]} {z : Fin d → K} [DecidableEq I]

inductive Tree (I : Type) where
  | null
  | leaf (i : I)
  | fork (a b : Tree I)


namespace Tree
variable {t t' t₁ t₂ : Tree I} {S U : Finset I} {e : I} {x y : Fin n → K}
    {f : Fin n → Fin n} {X Y : Matrix (Fin n) I K}

def keys : Tree I → Finset I
  | .null => ∅
  | .leaf i => {i}
  | .fork a b => a.keys ∪ b.keys

def depth : Tree I → ℕ
  | .null | .leaf _ => 0
  | .fork a b => max a.depth b.depth + 1

def Proper : Tree I → Prop
  | .null | .leaf _ => True
  | .fork a b => a.Proper ∧ b.Proper ∧ Disjoint a.keys b.keys

theorem exists_tree (S : Finset I) (h : ℕ) (hc : S.card ≤ 2^h) :
    ∃ t : Tree I, t.Proper ∧ t.keys = S ∧ t.depth ≤ h := by
  induction h generalizing S with
  | zero =>
    rw [pow_zero] at hc
    by_cases he : S.card = 0
    · exact ⟨.null,trivial,(card_eq_zero.mp he).symm,le_rfl⟩
    obtain ⟨i,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
    exact ⟨.leaf i,trivial,rfl,le_rfl⟩
  | succ h ih =>
    rw [pow_succ] at hc
    obtain ⟨U,hu,he⟩ := exists_subset_card_eq (s:=S) (min_le_left S.card (2^h))
    have hd := card_sdiff_add_card_eq_card hu
    obtain ⟨a,ha,ha',hA⟩ := ih U (by omega)
    obtain ⟨b,hb,hb',hB⟩ := ih (S \ U) (by omega)
    refine ⟨.fork a b,⟨ha,hb,?_⟩,?_,?_⟩
    · rw [ha',hb']; exact disjoint_sdiff
    · rw [keys,ha',hb',union_sdiff_of_subset hu]
    · rw [depth];omega

variable (I) [Fintype I]
def limit := Nat.log 2 (Fintype.card I) + 1
def build : Tree I :=
  (exists_tree univ (limit I) (by rw [card_univ]
                                  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le)).choose

theorem built :
    (build I).Proper ∧ (build I).keys = univ ∧ (build I).depth ≤ limit I :=
  (exists_tree univ (limit I) (by rw [card_univ]
                                  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le)).choose_spec

end Tree
end Rank2.Keys

