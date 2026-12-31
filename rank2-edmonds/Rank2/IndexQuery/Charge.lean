import Rank2.IndexQuery.Search

/-! If the parent comparison fails with no returned index, at least
one excluded leaf lies underneath. -/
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

omit [DecidableEq K] in
theorem Found.positive {o : Option I} (he : Found X S E i j c o)
    (hn : ¬ Aligned X S i j c) : 0 < (S ∩ E).card + found o := by
  cases o with
  | some _ => simp [found]
  | none =>
    suffices 0 < (S ∩ E).card by simpa [found] using this
    by_contra! hh
    apply hn
    intro e h
    exact he e (mem_sdiff.mpr ⟨h,fun ht => by
      have := card_pos.mpr (show (S ∩ E).Nonempty from ⟨_,mem_inter.mpr ⟨h,ht⟩⟩)
      omega⟩)

omit [DecidableEq K] in
theorem Found.lift (he : Found X S E i j c (some e)) (U : Finset I) :
    Found X (S ∪ U) E i j c (some e) :=
  ⟨mem_union_left _ he.1,he.2⟩

omit [DecidableEq K] in
theorem Found.both {o : Option I} (h₁ : Found X S E i j c none) (h₂ : Found X U E i j c o) :
    Found X (S ∪ U) E i j c o := by
  cases o with
  | some e => exact ⟨mem_union_right _ h₂.1,h₂.2⟩
  | none =>
    intro e he
    obtain ⟨h,h'⟩ := mem_sdiff.mp he
    rcases mem_union.mp h with hl|hr
    · exact h₁ e (mem_sdiff.mpr ⟨hl,h'⟩)
    · exact h₂ e (mem_sdiff.mpr ⟨hr,h'⟩)

theorem charge {o : Option I} (hd : Disjoint t₁.keys t₂.keys)
    (hp : 0 < ((t₁.keys ∪ t₂.keys) ∩ E).card + found o) :
    129 + (toll E t₁ none + toll E t₂ o) ≤ toll E (fork t₁ t₂) o ∧
    129 + (toll E t₁ o + 0) ≤ toll E (fork t₁ t₂) o := by
  let d := max t₁.depth t₂.depth
  let a := (t₁.keys ∩ E).card
  let b := (t₂.keys ∩ E).card
  have hc : ((t₁.keys ∪ t₂.keys) ∩ E).card = a+b := by
    rw [union_inter_distrib_right,card_union_of_disjoint
      (hd.mono inter_subset_left inter_subset_left)]
  have h₁ : t₁.depth * a ≤ d*a := Nat.mul_le_mul_right _ (le_max_left ..)
  have h₂ : t₂.depth * b ≤ d*b := Nat.mul_le_mul_right _ (le_max_right ..)
  have h₃ : t₁.depth * found o ≤ d*found o := Nat.mul_le_mul_right _ (le_max_left ..)
  have h₄ : t₂.depth * found o ≤ d*found o := Nat.mul_le_mul_right _ (le_max_right ..)
  rw [hc] at hp
  have hX := Nat.add_le_add h₁ (Nat.add_le_add h₂ h₄)
  have hY := Nat.add_le_add h₁ h₃
  have hb : t₁.depth*a+t₂.depth*(b+found o)+1 ≤ (d+1)*(a+b+found o) := by
    rw [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_add]
    omega
  have hu : t₁.depth*(a+found o)+1 ≤ (d+1)*(a+b+found o) := by
    rw [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_add]
    omega
  simp only [toll,keys,depth,hc,Nat.mul_assoc,show found (none : Option I) = 0 from rfl,Nat.add_zero]
  unfold d a b at *
  omega

end Tree
end Rank2.Keys

