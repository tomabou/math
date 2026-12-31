import Rank2.IndexTree.Init

/-! Recompute the information at one internal node. -/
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

abbrev Aux (d n : ℕ) := Both (Point d) (Dict n)
abbrev Join (d n : ℕ) (t₁ t₂ : Tree I) := Both (Aux d n) (Both (t₁.Bank n) (t₂.Bank n))

def carry (t₁ t₂ : Tree I) (a : Fast.Labels d n) :
    Code (Join d n t₁ t₂) ((fork t₁ t₂).Bank n) :=
  let L : Code (Join d n t₁ t₂) (Node n) := Code.seq (Code.seq .snd .fst) .fst
  let R : Code (Join d n t₁ t₂) (Node n) := Code.seq (Code.seq .snd .snd) .fst
  .pair (.seq (.pair .fst (.pair L R)) (.seq (gate a) .fst)) .snd

theorem carry_ok (ha : Fast.LabelsOK a w P) (hz : Stage.Alphabet g h z)
    (hs : Sound g h X t₁ u₁) (ht : Sound g h X t₂ u₂) (R : Fin n → Fin n → Fin n) :
    ∃ y, Meets ((carry t₁ t₂ a).run (height g) ((z,R),u₁,u₂)) y (n*86+2*w) (bump P n h) ∧
      Sound g h X (fork t₁ t₂) y := by
  obtain ⟨f,M,hp,hf,hb⟩ := gate_ok (L:=R) (f:=u₁.1.2) (t:=u₂.1.2) ha hz hs.top.1 ht.top.1
  let v : Join d n t₁ t₂ K := ((z,R),u₁,u₂)
  have he : Meets ((.pair .fst (.pair (.seq (.seq .snd .fst) .fst)
      (.seq (.seq .snd .snd) .fst)) : Code (Join d n t₁ t₂) (Gate d n)).run (height g) v)
      ((z,R),u₁.1,u₂.1) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hr : Meets ((.snd : Code (Join d n t₁ t₂) _).run (height g) v)
      (u₁,u₂) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hk := hp.seq (Cost.fst hp.left.low M)
  refine ⟨_,(pair_meets (seq_meets he hk.run) hr).weaken (by omega) (by omega),
    hs.top.glue ht.top hf hb,hs,ht⟩

end Tree
end Rank2.Keys

