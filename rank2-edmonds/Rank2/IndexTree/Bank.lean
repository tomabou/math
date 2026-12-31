import Rank2.IndexTree.Stamp

/-! A node and its children are fixed pairs of table handles. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Keys
open Matrix Run Code Polynomial Internal Local Finset
variable {n d w u v h b m l r : ℕ} {K I J : Type} [Field K]
    {g : Gauge K} {P Q : ℕ[X]} {z : Fin d → K} [DecidableEq I]

namespace Tree
variable {t t' t₁ t₂ : Tree I} {S U : Finset I} {e : I} {x y : Fin n → K}
    {f : Fin n → Fin n} {X Y : Matrix (Fin n) I K}

def details (n : ℕ) : Tree I → Wire
  | .null | .leaf _ => Flag
  | .fork a b => Both (Both (Node n) (a.details n)) (Both (Node n) (b.details n))

abbrev Bank (n : ℕ) (t : Tree I) := Both (Node n) (t.details n)

def Sound (g : Gauge K) (h : ℕ) (X : Matrix (Fin n) I K) :
    (t : Tree I) → t.Bank n K → Prop
  | .null,a => Stamp g h X ∅ a.1
  | .leaf e,a => Stamp g h X {e} a.1
  | .fork t u,a => Stamp g h X (t.keys ∪ u.keys) a.1 ∧
      Sound g h X t a.2.1 ∧ Sound g h X u a.2.2

variable {a : t.Bank n K}

theorem Sound.top (ha : Sound g h X t a) : Stamp g h X t.keys a.1 := by
  cases t with
  | null => exact ha
  | leaf _ => exact ha
  | fork _ _ => exact ha.1

theorem Sound.change (ha : Sound g h X t a) (he : ∀ e ∈ t.keys, ∀ i, Y i e = X i e) :
    Sound g h Y t a := by
  induction t with
  | null => exact ha.top.transfer he
  | leaf _ => exact ha.top.transfer he
  | fork p q hp hq =>
    exact ⟨ha.top.transfer he,hp ha.2.1 (fun _ h => he _ (mem_union_left _ h)),
      hq ha.2.2 (fun _ h => he _ (mem_union_right _ h))⟩

theorem Sound.low (ha : Sound g h X t a) : Low g h (t.Bank n) a := by
  have h₀ : Low g h (Node n) a.1 := ⟨ha.top.1,fun _ => trivial⟩
  refine ⟨h₀,?_⟩
  clear h₀
  induction t with
  | null | leaf _ => trivial
  | fork p q hp hq =>
    have hl := ha.2.1
    have hr := ha.2.2
    exact ⟨⟨⟨hl.top.1,fun _ => trivial⟩,hp hl⟩,⟨⟨hr.top.1,fun _ => trivial⟩,hq hr⟩⟩

end Tree
end Rank2.Keys

