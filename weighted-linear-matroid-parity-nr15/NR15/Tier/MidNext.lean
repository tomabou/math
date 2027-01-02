import NR15.Tier.MidFund
/-! Motion, consumption and individual movement have a common interface
for the executable iteration. In particular no price is charged to an
unobserved flip of the comparison witness. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Mid
open NR53 NR53.Snapshot NR15.Digit NR15.Flag NR15.Flag.Tail
open NR15.Tier.Study (span radius radius_bound)
open Finset
variable {F : Type} [Field F] [DecidableEq F] {σ δ : ℝ}
  {t : Stage F} {h b q f n d k l g u a j m : ℕ}
  {V W : t.Snapshot} {X Y : Selection t.pairs} {B C : Counts}

abbrev On (t : Stage F) (f : ℕ) (U : t.Snapshot)
    (V : t.Snapshot) (Y : Selection t.pairs) (C : Counts) (u a l k g : ℕ) :=
  Execution t.array.matrix t.charge f (f*radius t*radius t) (radius t) 0 (cutoff (radius t))
    U U.chosen V Y C u a l k g

def Next (t : Stage F) (f : ℕ) (V : t.Snapshot) (X : Selection t.pairs)
    (W : t.Snapshot) (Y : Selection t.pairs) (m : ℕ) : Prop :=
  ∀ U B u a l k g, On t f U V X B u a l k g →
    ∃ C u' a' l' k' g', On t f U W Y C u' a' l' k' g' ∧
    g+B.special < g'+C.special ∧
    energy (radius t) g k l B.special + m ≤ energy (radius t) g' k' l' C.special

def debit (h t k : ℕ) := h*h*side h t + h*k

local notation "R" => radius t
local notation "A" => t.array.matrix
local notation "c" => t.charge

theorem travel {H : Selection t.pairs} {d δ : ℕ}
    (wide : cutoff R < V.live.card)
    (tree : pending V ≤ 3 * V.live.card)
    (agree : Y ∩ H = V.chosen ∩ H) (good : Guard f X Y V.marks H)
    (move : Shift A c (observed V H) W δ d)
    (ends : W.vertices < V.vertices ∨ cap R V.live.card ≤ δ) :
    Next t f V X W Y (debit R V.live.card (distance X Y)) := by
  intro U B u a l k g pre
  have v := pre.travel (Nat.zero_lt_of_lt wide) tree agree good move
    (ends.imp_right (And.intro wide))
  refine ⟨_,_,_,_,_,_,v,?_,?_⟩
  · erw [show charge R 0 (cutoff R) V.live.card δ = side R V.live.card from ite_eq_left wide]; simp only [Counts.append,observeCounts,shiftCount,side]
    exact Nat.add_lt_add_right (Nat.lt_add_of_pos_right (Nat.succ_pos _)) _
  erw [show charge R 0 (cutoff R) V.live.card δ = side R V.live.card from ite_eq_left wide]; simp only [Counts.append,observeCounts,shiftCount]
  unfold energy volume debit
  exact le_of_eq (by ring_nf; try rfl)

theorem take {H K Z : Selection t.pairs} {T : Selection t.rows} {d δ : ℕ}
    (wide : cutoff R < V.live.card) (hf : 0 < f)
    (tree : pending V ≤ 3 * V.live.card)
    (agree : Y ∩ H = V.chosen ∩ H) (good : Guard f X Y V.marks H)
    (move : Shift A c (observed V H) W δ d)
    (tight : Tight A (markedCost c W.marks) W.dual W.chosen W.live K T)
    (less : T.card < W.live.card)
    (new : Z ∩ changed Y Z = K ∩ changed Y Z) :
    Next t f V X (consume W K T Y Z) Z
      (debit R V.live.card (distance X Y + distance Y Z)) := by
  intro U B u a l k g pre
  have v := pre.take hf tree agree good move tight less Z new
  refine ⟨_,_,_,_,_,_,v,?_,?_⟩
  · erw [show charge R 0 (cutoff R) V.live.card δ = side R V.live.card from ite_eq_left wide]; simp only [Counts.append,observeCounts,shiftCount,side]
    exact Nat.add_lt_add_right (Nat.lt_add_of_pos_right (Nat.succ_pos _)) _
  erw [show charge R 0 (cutoff R) V.live.card δ = side R V.live.card from ite_eq_left wide]; simp only [Counts.append,observeCounts,shiftCount]
  unfold energy volume debit
  exact le_of_eq (by ring_nf; try rfl)

theorem direct {K Z : Selection t.pairs} {T : Selection t.rows}
    (wide : cutoff R < V.live.card) (hf : 0 < f)
    (tree : pending V ≤ 3 * V.live.card)
    (tight : Tight A (markedCost c V.marks) V.dual V.chosen V.live K T)
    (less : T.card < V.live.card)
    (new : Z ∩ changed X Z = K ∩ changed X Z) :
    Next t f V X (consume V K T X Z) Z (debit R V.live.card (distance X Z)) := by
  intro U B u a l k g pre
  have e : observed V (changed X X) = V := by simp [observed,changed,align]
  have p : Shift A c (observed V (changed X X)) V 0 0 := by erw [e]; exact Shift.id pre.valid
  have v := take (t:=t) wide hf tree (H:=changed X X) (by simp [changed])
    (Guard.full hf X X _) p tight less new
  rw [show distance X X = 0 by simp [distance],zero_add] at v
  exact v _ _ _ _ _ _ _ pre

theorem individual (ok : W.valid A c) (same : V.amount c = W.amount c)
    (marks : V.marks = W.marks) (sub : W.live ⊆ V.live)
    (shrink : 8*W.vertices ≤ 7*V.vertices) (pos : 0 < V.vertices)
    (old : X.card ≤ f*R*R) (new : W.chosen.card ≤ f*R*R) :
    Next t f V X W W.chosen (R*R*R) := by
  intro U B u a l k g pre
  have v := pre.individual ok same marks sub shrink pos old new
  refine ⟨_,_,_,_,_,_,v,?_,?_⟩
  · simp only [Counts.append];omega
  simp only [Counts.append,energy,volume]
  ring_nf
  omega

end NR15.Mid
