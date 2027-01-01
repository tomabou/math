import FastLDMI.Tier.Small.Quiet

/-! # Account for the touched entries of an ordinary branch -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Small
open Arbor Traverse Stream Polar Polar.Frontier Pulse MM MM.Schur Material
open Emit (ordinal ordinal_len)
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {a b p q m n k H : ℕ} {x y : Traverse.State V K} {t : Policy}
  {r : Axis V} {s s' : Traverse.Entry V K} {e : V ≃ Fin m}
  {es : List (Traverse.Entry V K)} {F : Jobs V K k}
  {α β : Fin k} {i j h : Fin m} {u w : Fin n}
  {A B : Sq K (m+n)} {G L : Square K m k}
  {D : Finset (Fin m)} {Z : Finset V}


variable [DecidableEq K]

omit [Fintype V] in
theorem spread_mem (e : V ≃ Fin m) (d : Good s) {i : Fin (m+n)}
    (g : Stream.spread n e s i ≠ 0) : i ∈ (members n e s).val := by
  rw [members,Rectangular.indices_mem,bitAt_val]
  by_cases z : i.val < m
  · rw [Stream.spread,dif_pos z] at g
    rw [area,dif_pos z,decide_eq_true_eq]
    exact Stream.support e d g
  simp [Stream.spread,z] at g

omit [Fintype V] in
theorem weight_le (n : ℕ) (e : V ≃ Fin m) (d : Good s) :
    Rectangular.weight (Stream.spread n e s) ≤ s.item.scope.card := by
  rw [← members_length n e s,← List.toFinset_card_of_nodup (members_nodup ..)]
  exact card_le_card (fun i h => List.mem_toFinset.mpr (spread_mem e d (mem_filter.mp h).2))

def quietFee (m n p x r : ℕ) :=
  localFee m n p + (26+(m+n)*(x+83)+p*(14+r*73))

omit [Fintype V] in
theorem quiet_time (e : V ≃ Fin m) (u : Fin n) (A : Sq K (m+n)) (d : Good s)
    {f : Fin (m+n) → Pulse Bool}
    (g : ∀ i, (f i).time ≤ a) (w : (univ.filter (fun i => (f i).val)).card ≤ b) :
    (quiet e s u f A).time ≤ quietFee m n s.item.scope.card a b := by
  let p := Material.paint A (Pending.link K (e s.item.hub) u)
  let x := Rectangular.partialAt (ordinal (m+n)) p
    (Fin.castAdd n (e s.origin)) (Stream.spread n e s) f
  have k := padded_time n e s
  have q := Rectangular.partial_time (ordinal (m+n)) p (Fin.castAdd n (e s.origin))
    (Stream.spread n e s) g
  rw [ordinal_len] at q
  have j := q.trans (Nat.add_le_add_left
    (Nat.mul_le_mul (weight_le n e d)
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ w) _)) _)
  have l := insertion_time e s x.val
  simp only [quiet,bind_time,attach_val,attach_time,source_time,source_val,padded_val,
    quietFee,localFee]
  unfold x p at *
  omega

end
end FastLDMI.Tier.Small
