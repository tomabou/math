import Rank2.IndexTree.Join

/-! Update the indicated leaf and just its ancestors. Descendants
whose range does not contain the index return the old bank directly. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Keys
open Matrix Run Code Polynomial Internal Local Finset
variable {n d w u v h b m l r : ℕ} {K I J : Type} [Field K]
    {g : Gauge K} {P Q : ℕ[X]} {z : Fin d → K} [DecidableEq I]

namespace Tree
variable {t t' t₁ t₂ : Tree I} {S U : Finset I} {e : I} {x y : Fin n → K}
    {f : Fin n → Fin n} {X Y : Matrix (Fin n) I K}
variable [DecidableEq K] {a : Fast.Labels d n} {R : Fin n → Fin n → Fin n}
    {u₀ : t.Bank n K} {u₁ : t₁.Bank n K} {u₂ : t₂.Bank n K}

abbrev In (d n : ℕ) (t : Tree I) := Both (Both (Aux d n) (Point n)) (t.Bank n)

def edit (a : Fast.Labels d n) (e : I) : (t : Tree I) → Code (t.In d n) (t.Bank n)
  | .null => .snd
  | .leaf i => if e = i then .pair (.pair (.seq .fst .snd) (labels n)) (.flag false)
      else .snd
  | .fork t u =>
    if e ∈ t.keys ∪ u.keys then
      let l : Code ((fork t u).In d n) (t.Bank n) := Code.seq (.pair .fst (.seq (.seq .snd .snd) .fst)) (edit a e t)
      let r : Code ((fork t u).In d n) (u.Bank n) := Code.seq (.pair .fst (.seq (.seq .snd .snd) .snd)) (edit a e u)
      .seq (.pair (.seq .fst .fst) (.pair l r)) (carry t u a)
    else .snd

def agrees (e : I) (X Y : Matrix (Fin n) I K) :=
  ∀ j, j ≠ e → ∀ i, Y i j = X i j

omit [DecidableEq K] in
theorem outside (h₀ : Sound g h X t u₀) (he : e ∉ t.keys) (hY : agrees e X Y) :
    Sound g h Y t u₀ :=
  h₀.change (fun i hi => hY _ (by rintro rfl; contradiction))

def bill (n w : ℕ) := n*86+2*w+1
def onPath (n w : ℕ) (e : I) (t : Tree I) :=
  if e ∈ t.keys then (t.depth+1)*bill n w else 0

omit [DecidableEq K] in
theorem fork_charge (he : e ∈ t₁.keys ∪ t₂.keys) (hd : Disjoint t₁.keys t₂.keys)
    (n w : ℕ) :
    onPath n w e t₁ + onPath n w e t₂ + (n*86+2*w) ≤ onPath n w e (.fork t₁ t₂) := by
  simp only [onPath,keys,depth,he,ite_true]
  rw [Nat.add_mul (max _ _ + 1),Nat.one_mul]
  rcases mem_union.mp he with h|h
  · rw [ite_eq_left h,ite_eq_right (disjoint_left.mp hd h),Nat.add_zero]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.le_succ _)
  · rw [ite_eq_left h,ite_eq_right (disjoint_right.mp hd h),Nat.zero_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.le_succ _)

theorem edit_out (he : e ∉ t.keys) (a : Fast.Labels d n) :
    edit a e t = .snd := by
  cases t with
  | null => rfl
  | leaf i => rw [edit,ite_eq_right (by simpa [keys] using he)]
  | fork t u => rw [keys] at he; rw [edit,ite_eq_right he]

end Tree
end Rank2.Keys

