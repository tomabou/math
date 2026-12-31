import Rank2.Forest.Visit

/-! The gap proof permits additional requests from saved records.
It never uses the converse direction of the projected row tests. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Circuit Charge Pencil
open scoped Classical

variable {m n p r k d : ℕ} {K : Type} [Field K] {Y : Memory m p}
    {C : Mid m K} {R : EntryTable m p K} {v u₀ : Probe p K}
    {single : Bool} {o : Visit Y} {L : Matrix (Fin n) (Line m) K}
    {a : Data n p m K} {s : Support m} {x : Fin m → K}

theorem Visit.Valid.demand (ho : o.Valid single k C R v u₀) :
    requests (Y.forest.pieces C (R*v)) (o.Good k) (Y.forest.tested C (R*v)).blocked k ≤
      o.demand := by
  apply Nat.add_le_add ho.tables.silent
  apply Finset.card_le_card_of_injOn (fun i : Y.forest.Chosen => i.val)
  · intro i hi
    obtain ⟨_,hn,hs⟩ := Finset.mem_filter.mp hi
    exact by_contra fun h => hn ⟨hs,h⟩
  · exact fun _ _ _ _ h => Subtype.ext h

theorem State.finished (hs : State a s x r L C R) (hp : Y.Prepared C R v)
    (ho : o.Valid single k C R v u₀) (hl : L * Y.forest.Q C (R*v) = 0)
    (ha : ¬o.Advance single d) (hd : 0 < d) (hk : 0 < k) (hsize : 8*m ≤ k*d) :
    Pencil.rank a s < r+d := by
  obtain ⟨hf,hf'⟩ := Visit.finished ha hd
  have hv := hp.valid.pass (good := o.Good k) hl
    (fun i hi => (ho.passed hf i hi x).1) (fun i hi => (ho.passed hf i hi x).2)
  have hm := hp.valid.mark (Y.forest.flag C (R*v))
  have hn := (Nat.mul_le_mul_left 8 ho.demand).trans_lt hf'
  obtain ⟨P,hP,rfl,rfl,rfl⟩ := hs
  exact @Atlas.Valid.stops m K Y.nodes _ _ (Y.forest.tested _ _)
    _ x (o.Good k) n p r d k a s P (fun i => inferInstanceAs (Decidable (o.Good k i))) hP hm hv hk hsize hn

end Rank2.Forest
