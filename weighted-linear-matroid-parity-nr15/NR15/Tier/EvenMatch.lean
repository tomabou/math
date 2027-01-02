import NR15.Tier.EvenAxis

/-!
The physically constructed contacts give the same matrix as the O1
copies. This includes repeated tags and the artificial extra pair.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Builder
open NR53 Matrix Ordinary Sum NR53.Skew
variable {F W D : Type} [Field F] [DecidableEq W]
  {x : Input F} {K : Matrix (B x) W F} {f : B x ⊕ W → F}
  {U : Set (B x)} {leg : D → B x ⊕ W} {e : D → Y x}
  (p : Represents x K f leg (locY x ∘ e))

include p in
theorem match_candidate (j : D) (r : Rows (B x)) :
    data (extend (white x) (contactMatrix x) (probe x)) (copies U (white x) e) r
      (inr (inr j)) =
    data (table (white x) K f) (tag U (white x = true) leg) r (inr (inr j)) := by
  simp only [data, Matrix.of_apply, copies, tag, Function.comp_apply]
  cases h : leg j with
  | inl i =>
    have m : slot x (locY x (e j)) = i.val := p.blackSlot _ _ h
    rcases r with ((a|a)|u)
    · have n : 2*a.val ≠ 2*i.val + 1 := by omega
      simp [raw, extend, contact_at, m, i.isLt, unit, n, rowAxis, dRow]
    · simp [raw, extend, contact_at, m, i.isLt, unit, rowAxis, dRow, Pi.single_apply,
        Fin.ext_iff]
      split_ifs <;> first | rfl | omega
    · simp [raw, extend, probe_real, m, i.isLt, dRow]
  | inr y =>
    have m : ¬slot x (locY x (e j)) < black x := not_lt_of_ge (p.whiteSlot _ _ h)
    have v : ∀ i : B x, contact x i.val (locY x (e j)) = K i y := p.contactAt _ _ h
    have t : whiteTest x (locY x (e j)) = f (inr y) := p.whiteAt _ _ h
    rcases r with ((a|a)|u) <;>
      simp [raw, extend, table, probe_real, contact_at, m, rowAxis, v, t] <;> grind

include p in
theorem match_input :
    data (extend (white x) (contactMatrix x) (probe x)) (copies U (white x) e) =
      data (table (white x) K f) (tag U (white x = true) leg) := by
  ext r k
  rcases k with (⟨i,c⟩|⟨u,c⟩|j)
  · cases c <;> rfl
  · have eq := u.property
    cases c
    · rfl
    · rcases r with ((i|i)|v) <;>
        simp [data, copies, tag, extend, table, probe_e, probe_d, p.test, eq]
  · exact match_candidate p j r

variable [Fintype W] [Fintype D] [Fintype (Sel U (white x = true) D)]
  {z : Rows (B x) ⊕ Sel U (white x = true) D → F}
  {v : Option (Site x) → F}

include p in
omit [Fintype W] [Fintype D] in
theorem postpivot_lift (inj : Function.Injective e)
    (h : Response F (nullspace (ordinary (white x) K f U (white x = true) leg)) z)
    (r : Response F (padded (border (bipartite (contactMatrix x)) (probe x))
         (toggles U e)) v) :
    ∃ t : F, t ≠ 0 ∧ diagram F (copies U (white x) e) z =
      t • embed (contactMatrix x) (white x) (probe x) v := by
  apply lift_response (probe_mono x) inj _ r
  rw [match_input p]
  exact h

end NR15.Tier.Builder
