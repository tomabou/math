import FastLDMI.Tier.Small.Busy

/-! # A restricted opening that retains designated entries and remains alternating -/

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


variable {c : Fin (m+n) → Fin (m+n) → Prop}

omit [Fintype V] in
theorem preserved (d : Rectangular.Matches c A B) (v : Ink K (m+n)) :
    Rectangular.Matches c (Material.paint A v) (Material.paint B v) := by
  intro i j h
  rw [paint_eq,d i j h,paint_eq]

theorem contacts (r : Axis V) (e : V ≃ Fin m)
    (d : Rectangular.Matches c A B) (s : Traverse.Entry V K) :
    Rectangular.Matches c (applyList A (drops r n e s)) (applyList B (drops r n e s)) := by
  intro i j h
  rw [drops,Pending.add_exact,d i j h,Pending.add_exact]

variable [DecidableEq K]

def quiet (e : V ≃ Fin m) (s : Traverse.Entry V K) (u : Fin n)
    (f : Fin (m+n) → Pulse Bool) (A : Sq K (m+n)) := do
  let Y ← attach e s u A
  let h ← source n e s
  let r ← padded n e s
  let B ← Rectangular.partialAt (ordinal (m+n)) Y h r f
  insertion e s B

theorem quiet_alt (r : Axis V) (e : V ≃ Fin m) (d : Good s)
    (u : Fin n) (f : Fin (m+n) → Pulse Bool) (g : Alt A) :
    Alt (quiet e s u f A).val := by
  simp only [quiet,bind_val,attach_val,insertion_val r e d]
  apply result_alt
  rw [Rectangular.partialAt,bind_val]
  exact Rectangular.update_alt _ (paint_alt g _) _ _ (Rectangular.indices_nodup ..)

theorem quiet_eq (r : Axis V) (e : V ≃ Fin m) (d : Good s) (z : s.frame = none)
    (w u : Fin n) (g : Alt A) (h : Symmetric c)
    {f : Fin (m+n) → Pulse Bool}
    (y : ∀ i j, c i j → Stream.spread n e s i ≠ 0 →
        c (Fin.castAdd n (e s.origin)) j ∧ (f j).val) (p : Rectangular.Matches c B A) :
    Rectangular.Matches c (quiet e s u f B).val (applyList A (tick r e s w u)) := by
  rw [tick_eq r e z]
  simp only [quiet,bind_val,attach_val,source_val,padded_val,insertion_val r e d]
  exact contacts r e (Rectangular.partial_eq _ (paint_alt g _) h y (preserved p _)) _

end
end FastLDMI.Tier.Small
