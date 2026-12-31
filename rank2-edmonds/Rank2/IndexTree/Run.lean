import Rank2.IndexTree.Edit

/-! Cost and soundness for the same path update. -/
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

theorem edit_ok (ha : Fast.LabelsOK a w P) (hz : Stage.Alphabet g h z)
    (ht : t.Proper) (hs : Sound g h X t u₀) (he : agrees e X Y)
    (hb : Stage.Bounded g h x) (hx : ∀ i, x i = Y i e) (R : Fin n → Fin n → Fin n) :
    ∃ y, Meets ((edit a e t).run (height g) (((z,R),x),u₀)) y (onPath n w e t) (bump P n h) ∧
      Sound g h Y t y := by
  induction t with
  | null =>
    exact ⟨u₀,⟨rfl,Nat.zero_le _,Nat.zero_le _⟩,outside hs (notMem_empty _) he⟩
  | leaf i =>
    by_cases hi : e = i
    · subst i
      let v : In d n (leaf e) K := (((z,R),x),u₀)
      have h₁ : Meets ((.seq .fst .snd : Code (In d n (leaf e)) _).run (height g) v)
          x 0 0 := ⟨rfl,le_rfl,le_rfl⟩
      have hh := pair_meets (pair_meets h₁ (labels_ok g v n).run) (Cost.flag g v false).run
      rw [edit,ite_eq_left rfl]
      exact ⟨_,hh.weaken (by simp [onPath,keys,depth,bill]; omega) (by omega),stamp_one e hb hx⟩
    · have hn : e ∉ (leaf i).keys := by simpa [keys] using hi
      rw [edit_out hn]
      exact ⟨u₀,⟨rfl,Nat.zero_le _,Nat.zero_le _⟩,outside hs hn he⟩
  | fork l r ih il =>
    by_cases hi : e ∈ l.keys ∪ r.keys
    · obtain ⟨v,hv,hs₁⟩ := ih ht.1 hs.2.1
      obtain ⟨y,hy,hs₂⟩ := il ht.2.1 hs.2.2
      obtain ⟨u,hu,ht'⟩ := carry_ok ha hz hs₁ hs₂ R
      let A := In d n (fork l r)
      let a₀ : A K := (((z,R),x),u₀)
      have h₀ : Meets ((.seq .fst .fst : Code A (Aux d n)).run (height g) a₀)
          (z,R) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
      have h₁ : Meets ((.pair .fst (.seq (.seq .snd .snd) .fst) : Code A (l.In d n)).run
          (height g) a₀) (((z,R),x),u₀.2.1) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
      have h₂ : Meets ((.pair .fst (.seq (.seq .snd .snd) .snd) : Code A (r.In d n)).run
          (height g) a₀) (((z,R),x),u₀.2.2) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
      have hm := pair_meets h₀ (pair_meets (seq_meets h₁ hv) (seq_meets h₂ hy))
      rw [edit,ite_eq_left hi]
      exact ⟨u,(seq_meets hm hu).weaken (by simpa only [Nat.zero_add] using fork_charge hi ht.2.2 n w) (by omega),ht'⟩
    · have hn : e ∉ (fork l r).keys := hi
      rw [edit_out hn]
      exact ⟨u₀,⟨rfl,Nat.zero_le _,Nat.zero_le _⟩,outside hs hn he⟩

end Tree
end Rank2.Keys

