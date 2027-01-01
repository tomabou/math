import FastLDMI.Tier.Pass.Old

/-! # Separation of unmarked branches from the principal pivot -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Pass
open Arbor Traverse Stream Focus Polar Polar.Frontier Pulse MM MM.Schur Material
open Emit (ordinal ordinal_len)
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {a b p q m n k H : ℕ} {x y : Traverse.State V K} {t : Policy}
  {r : Axis V} {s s' : Traverse.Entry V K} {e : V ≃ Fin m}
  {es : List (Traverse.Entry V K)} {F : Jobs V K k}
  {α β : Fin k} {i j h : Fin m} {u w : Fin n}
  {A B : Sq K (m+n)} {G L : Square K m k}
  {D : Finset (Fin m)} {Z : Finset V}


theorem inactive (p : (F α).frame = none) :
    Disjoint (mandatory F k) {left α,right α} := by
  rw [Finset.disjoint_left]
  intro i u h
  obtain ⟨β,_,v⟩ := mem_biUnion.mp u
  have d : β ≠ α := by
    intro e; subst β
    simp [activeAt,activate,p] at v
  exact Finset.disjoint_left.mp (slots_disjoint d) (by
    rcases activeAt_cases F β v with rfl|rfl <;> simp) h

theorem away (d : Regular t F) (v : idle t e D F α) :
    Trial.Separate (· ∈ D.disjSum (mandatory F k)) (axes e F α) := by
  rintro (i|i) p q
  · exact v.2 ⟨e.symm i,q,by simpa using p⟩
  exact Finset.disjoint_left.mp (inactive (d.plain α v.1)) (by simpa using p) q

theorem reflects (d : Regular t F) (r : Axis V) (e : V ≃ Fin m) (D : Finset (Fin m))
    (h : n ≤ k) (G : Square K m k) :
    Reg (Pending.decode (down (edited t r e D F) n h G)) (D.disjSum (mandatory F k)) ↔
    Reg (Pending.decode G) (D.disjSum (mandatory F k)) := by
  induction n generalizing G with
  | zero => rfl
  | succ n ih =>
    rw [down,Function.comp_apply,ih,edited]
    by_cases v : idle t e D F ⟨n,h⟩
    · rw [keep_true v,decoding (d.good _)]
      exact preserve_reg (acts (d.good _) e) (away d v) _
    rw [keep_false v]
    rfl

theorem moves (d : Regular t F) (r : Axis V) (h : n ≤ k)
    (p : Pivot (Pending.decode G) (D.disjSum (mandatory F k)) (Pending.decode L))
    (e : V ≃ Fin m) :
    Pivot (Pending.decode (down (edited t r e D F) n h G)) (D.disjSum (mandatory F k))
      (Pending.decode (down (edited t r e D F) n h L)) := by
  induction n generalizing G L with
  | zero => exact p
  | succ n ih =>
    rw [down,Function.comp_apply,Function.comp_apply]
    apply ih
    by_cases v : idle t e D F ⟨n,h⟩
    · rw [edited,keep_true v,decoding (d.good _),decoding (d.good _)]
      exact forward (acts (d.good _) e) (away d v) p
    rw [edited,keep_false v]
    exact p

theorem kept_alt (P : Fin k → Prop) [DecidablePred P] (r : Axis V) (e : V ≃ Fin m)
    (F : Jobs V K k) (α : Fin k) (g : Alt G) : Alt (keep P (edit r e F) α G) := by
  by_cases h : P α
  · rw [keep_true h]; exact result_alt g _
  rw [keep_false h]; exact g

theorem down_alt (P : Fin k → Prop) [DecidablePred P] (r : Axis V) (e : V ≃ Fin m)
    (F : Jobs V K k) (h : n ≤ k) (g : Alt G) : Alt (down (keep P (edit r e F)) n h G) := by
  induction n generalizing G with
  | zero => exact g
  | succ n ih => exact ih _ (kept_alt _ _ _ _ _ g)

theorem middle_alt (t : Policy) (r : Axis V) (e : V ≃ Fin m) (D : Finset (Fin m))
    (F : Jobs V K k) {R : Matrix V V K} (g : Alt R) : Alt (middle t r e D F R) :=
  down_alt (live t e D F) r e F le_rfl (result_alt (seed_alt _ e g) _)

end
end FastLDMI.Tier.Pass
