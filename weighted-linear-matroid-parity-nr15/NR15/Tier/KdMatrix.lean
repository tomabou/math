import NR15.Tier.KcEntry
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
open Contacts Finset
variable {F : Type} [Field F] [DecidableEq F] {J : Type*} {U : J → ℝ}
variable {u : Supply F} {live : Mem Bool} {n : ℕ}

open NR53.Branched Rescan.Period Rescan.Period.Partition Phys Wedge Wedge.Recover
open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested Book.Double
open Matrix Skew
open scoped Classical
variable {h : Plan u.1.1 u} {L : Set (Fin u.1.1)} {part : Rescan.Period.Partition u.1.1}
  {P : FamilyOut F (Fin u.1.1)}
  {A₀ : Wedge.Ext F (Fin u.1.1 → F) ≃ₗ[F] Wedge.Ext F (Fin u.1.1 → F)}
  {Θ : Fin u.1.1 → Tagged F (Fin u.1.1) (Fin u.1.1)}
  {d₀ : Fin u.1.1 → Option (Fin u.1.2.1)}
  {A : Form F (Fin u.1.1 → F)} {f : Fin u.1.1 → ℤ}

variable {α : Wedge.Spin.Structure (Fin u.1.1)} {root : Fin u.1.1 → Fin u.1.1}

namespace Flow
variable (q : Flow h u.1.2.1 α f (voice u) P A₀)
  (m : Away u 0 u.1.2.1 α.zoneᶜ)
  (d : Displays u live α.zone)
  (c : Context h u.1.2.1 part α.zone P A₀ Θ d₀)

include q m in
theorem prices_top (e : ∀ i ∉ α.zone, payline u 0 i = f i) :
    payline u u.1.2.1 = (f : Fin u.1.1 → ℤ) := by
  funext i
  by_cases v : i ∈ α.zone
  · exact (q.aligned i v).1
  exact (m.keep h (a:=i) v).2.1.trans (e _ v)

include q m d in
theorem at_top (p : payline u u.1.2.1 = (f : Fin u.1.1 → ℤ))
    (g : Blank α A)
    (o : recall root u.1.2 (color u) u.2.2.2.2 u.1.2.1 Set.univ A)
    (name : ∀ i ∈ α.zone, mark u 0 i = (root i).val)
    (off : ∀ i ∉ α.zone, root i = i)
    (stay : ∀ i ∈ α.zone, root i ∈ α.zone)
    (i j : Fin u.1.1) (a : color u i = true) (b : color u j = false) :
    (stock u live).table i.val j.val = tightMatrix f A i j := by
  rw [table_at a]
  change (if live i.val && decide (mark u u.1.2.1 i = mark u u.1.2.1 j) then 0
      else if payline u u.1.2.1 i+payline u u.1.2.1 j = 0 then u.2.2.2.2 i.val j.val else 0) = _
  simp only [p,Bool.and_eq_true,decide_eq_true_eq,d i]
  split
  next v =>
    have y : j ∈ α.zone := q.packed.whole i v.1 j v.2
    simp [tightMatrix,g _ _ (q.together i v.1 j y v.2)]
  next v =>
    have e : root i ≠ root j := by
      intro r
      by_cases l : i ∈ α.zone
      · have k : j ∈ α.zone := by
          by_contra t
          exact t ((r.trans (off j t)) ▸ stay i l)
        exact v ⟨l,q.stable i l j k (by rw [name i l,name j k,r])⟩
      by_cases k : j ∈ α.zone
      · exact l ((r.symm.trans (off i l)) ▸ stay j k)
      rw [off i l,off j k] at r
      exact Ne.symm Bool.false_ne_true (a.symm.trans ((congrArg (color u) r).trans b))
    have t := o i (Set.mem_univ _) a j (Set.mem_univ _) b e (by
      intro k w r
      have l : i ∈ α.zone := by
        by_contra y
        exact (m.2 k (Nat.zero_le _) w i y).1 r.1
      exact v ⟨l,h.same (w:=⟨k,w⟩) (in_field.mpr r.1) (in_field.mpr r.2) w le_rfl⟩)
    rw [t]
    rfl

include q m d c in
theorem view (p : payline u u.1.2.1 = (f : Fin u.1.1 → ℤ))
    (g : Blank α A) (l : Legal f (voice u) A)
    (o : recall root u.1.2 (color u) u.2.2.2.2 u.1.2.1 Set.univ A)
    (name : ∀ i ∈ α.zone, mark u 0 i = (root i).val)
    (off : ∀ i ∉ α.zone, root i = i)
    (stay : ∀ i ∈ α.zone, root i ∈ α.zone) :
    Packing.Ready.Access (c.top_ready (f:=f) (A:=A) d) (stock u live).table := by
  refine ⟨?_,?_⟩
  · intro i j e
    have t := recorded (L:=Set.univ) l (fun _ p => (p trivial).elim) (fun _ _ => rfl)
    by_contra u₀
    have r := t i j u₀
    have k : color u i = color u j :=
      ((stock u live).board_read i).2.2.symm.trans (e.trans ((stock u live).board_read j).2.2)
    have v : color u i = !color u i := k.trans r
    revert v
    cases color u i <;> decide
  intro i j a b
  exact q.at_top m d p g o name off stay i j
    (((stock u live).board_read i).2.2.symm.trans a)
    (((stock u live).board_read j).2.2.symm.trans b)

end Flow
end NR53.Recovery.Mid.Fir
