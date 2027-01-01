import FastLDMI.Tier.Contact.Serial

/-! # The first event covering two slots and the case of no meeting -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Contact
open Forced Visible Pass Arbor Traverse Stream Focus Polar Polar.Frontier Pulse MM MM.Schur Material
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
  {Y₀ Y₁ Y₂ P Q L₀ L₁ E₀ : Sq K m}
  {v : Visible.Inputs K m k} {c : Fin m → Prop} {J : Matrix (Fin m) (Fin m) (Option K)}


open TimeSplit

abbrev Meets (e : V ≃ Fin m) (F : Jobs V K k) (i j : Fin m) (n : ℕ) :=
  Sweep.Starts (Reform.zones e F) i j n

omit [Fintype V] [Field K] in
theorem meets_iff (e : V ≃ Fin m) (F : Jobs V K k) (α : Fin k) (i j : Fin m) :
    (Reform.zones e F α i ∧ Reform.zones e F α j) ↔ both e F α i j :=
  and_congr (Reform.zone_at ..) (Reform.zone_at ..)

omit [Fintype V] [Field K] in
theorem premature (h : Meets e F i j n) (v : α.val < n) : ¬both e F α i j :=
  fun u => (h.2 α).1 v ((meets_iff ..).mpr u)

theorem first (z : Route.Locus t F) (e : V ≃ Fin m) (i j : Fin m) :
    ∃ n, Meets e F i j n ∧ ∀ α : Fin k, α.val = n → both e F α i j := by
  let s := univ.filter fun α => both e F α i j
  by_cases h : s.Nonempty
  · let a := s.min' h
    have u : both e F a i j := (mem_filter.mp (s.min'_mem h)).2
    have r := (meets_iff ..).mpr u
    refine ⟨a.val,⟨a.isLt.le,fun b => ⟨?_,?_⟩⟩,fun α w => (Fin.ext w : α = a).symm ▸ u⟩
    · intro w f
      have c : a ≤ b := s.min'_le b (mem_filter.mpr ⟨mem_univ _,(meets_iff ..).mp f⟩)
      exact (not_lt.mpr c) w
    intro v
    rcases (show a ≤ b from v).eq_or_lt with j|j
    · subst b; exact iff_of_true r.1 r.2
    exact (Adapt.ordered_iff.mp (Reform.nested z.ordered e)) _ _ j _ _ r.1 r.2
  exact ⟨k, ⟨le_rfl,fun b => ⟨fun _ p => h ⟨b,mem_filter.mpr ⟨mem_univ _,(meets_iff ..).mp p⟩⟩,
      fun p => (b.isLt.not_ge p).elim⟩⟩,fun b p => (b.isLt.ne p).elim⟩

theorem up_to (d : Regular t F) (u : tiny t F α) (o : Adapt.Output K k m)
    (A : Sq K m) (h : n ≤ α.val) :
    Pass.up (Pass.keep (tiny t F) (post o)) n (h.trans α.isLt.le) A =
      Pass.up (post o) n (h.trans α.isLt.le) A := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let β : Fin k := ⟨n,h.trans α.isLt.le⟩
    rw [Pass.up_step _ β,Pass.up_step _ β,keep_true (d.lower (show β < α from h) u)]
    exact congrArg (post o β) (ih (by omega))

end
end FastLDMI.Tier.Contact
