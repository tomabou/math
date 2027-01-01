import FastLDMI.Tier.Forced.Column

/-! # Unmarked tests have a singleton auxiliary restriction -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Forced
open Visible Pass Arbor Traverse Stream Focus Polar Polar.Frontier Pulse MM MM.Schur Material
open Emit (ordinal ordinal_len)
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {a b p q m n k H : ℕ} {x y : Traverse.State V K} {t : Policy}
  {r : Axis V} {s s' : Traverse.Entry V K} {e : V ≃ Fin m}
  {es : List (Traverse.Entry V K)} {F : Jobs V K k}
  {α β : Fin k} {i j h : Fin m} {u w : Fin n}
  {A B : Sq K (m+n)} {G L : Square K m k}
  {D : Finset (Fin m)} {Z : Finset V}
  {z : Route.Locus t F} {M : Sq K m} {R : Matrix V V K}
  {X Y : Square K m k} {W : Rect K k m}
  {o : Adapt.Output K k m} {s₀ : Adapt.Stage K m}
  {f : Fin m → K} {q₀ : Fin m → ℤ}


theorem after (p : idle t e D F α) (g : Regular t F) (r : Axis V)
    (h : n ≤ k) (v : α.val < n) (a : Alt G) (x : virgin α G) :
    ∃ Y : Square K m k,
      Pass.down (edited t r e D F) n h G = Pass.down (edited t r e D F) α.val α.isLt.le Y ∧
        column α Y = Stream.base e (F α) := by
  induction n generalizing G with
  | zero => omega
  | succ n ih =>
    rw [Pass.down,Function.comp_apply]
    let i : Fin k := ⟨n,h⟩
    by_cases u : α = i
    · subst α
      rw [edited,keep_true (i:=i) p]
      exact ⟨_,rfl,issue_column g r e p.1 a x⟩
    refine ih (Nat.le_of_succ_le h) (lt_of_le_of_ne (Nat.le_of_lt_succ v) (fun x => u (Fin.ext x))) (kept_alt _ _ _ _ _ a) ?_
    by_cases z : idle t e D F i
    · rw [edited,keep_true z]
      exact x.kept g r e u
    rw [edited,keep_false z]
    exact x

theorem source (p : idle t e D F α) (g : Regular t F) (r : Axis V) (a : Alt R) :
    ∃ Y : Square K m k, Stream.result r e F R =
      Pass.down (edited t r e D F) α.val α.isLt.le Y ∧
        column α Y = Stream.base e (F α) := by
  rw [Pass.grouped g r e D]
  exact after p g r le_rfl α.isLt (middle_alt _ _ _ _ _ a) (virgin.begin g r p R)

theorem ticket (d : Regular t F) (v : tiny t F α) :
    Trial.ticket F α = {right α} := by
  have h : Trial.descendants F α = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i m
    obtain ⟨x,_,a⟩ := (Trial.descendant_slot ..).mp m
    rw [d.plain _ (d.lower x v)] at a
    contradiction
  simp [Trial.ticket_eq,h]

omit [Fintype V] [Field K] in
theorem empty (v : idle t e D F α) : Trial.restricted e (F α) D = ∅ := by
  apply eq_empty_of_forall_notMem
  intro i m
  obtain ⟨a,b⟩ := (Trial.mem_restricted ..).mp m
  exact v.2 ⟨_,b,by simpa using a⟩

end
end FastLDMI.Tier.Forced
