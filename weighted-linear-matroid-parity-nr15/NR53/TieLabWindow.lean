import NR53.TieLabRestartSign

/-! Keep each original orientation through an entire session by taking the symmetric difference of its endpoint masks. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Renew
open Finset Phase Packing Substitute.Pool Ordinary
open NR53.Interval
open Recovery.Extract
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {k : ℕ} {δ : ℝ} {d : Reader F} {r p h u t : ℕ}
variable {a : Settings} {s y : State F}
  {A : Mat F a.1.1 a.1.2} {w : Fin a.1.2 → ℤ} {L : Prices a.1.1 h}
open NR53.Interval.Restarting
variable {c : Fin a.1.2 → ℤ} {n N : ℕ}
open scoped symmDiff

def color (s : State F) (j : ℕ) := amount s.2.1.1 s.2.1.2.2 j

def tracks (a : Settings) (s y : State F) :=
  ∀ j : Fin a.1.2, color y j.val =
    if j ∈ selected a s ∆ selected a y then -color s j.val else color s j.val

theorem tracks.start : tracks a s s := by
  intro j
  simp

theorem tracks.next {z : State F} (e : tracks a s y) (f : tracks a y z) :
    tracks a s z := by
  intro j
  rw [f j,e j]
  by_cases i : j ∈ selected a s <;> by_cases k : j ∈ selected a y <;>
    by_cases l : j ∈ selected a z <;> simp [mem_symmDiff,i,k,l]

theorem tracks.update (v : Decoder k δ d) (q : Open a A w L s) :
    tracks a s (Rescan.update d a s) := by
  have mask : Masks (Rescan.update d a s).1 (selected a (Rescan.update d a s))
      (live a (Rescan.update d a s)) :=
    ⟨fun _ => chosen_iff.symm,fun _ => chosen_iff.symm⟩
  exact Restart.ByOwner.restart_sign q.full mask (q.tie v)

def exactSurvey (F : Type) [Field F] [DecidableEq F] : Scope F :=
  fun a s _ _ A w L => ∃ y, Entry a A w L y s ∧ tracks a y s

theorem at_entry (q : Current a A w L s) (r : Room a s N) (t : Light s N) :
    InView (exactSurvey F) (small a s) s N A w L := by
  obtain ⟨q',m,l,_⟩ := enrolled q r t
  exact ⟨q',m,l,s,⟨q',rfl,fun _ _ => Iff.rfl,.refl q.valid.basis⟩,.start⟩

theorem survey_lens (v : Decoder k δ d) : Lens (exactSurvey F) d := by
  constructor
  · intro _ _ _ _ _ _ _ q t
    obtain ⟨y,e,_⟩ := q.scope
    exact hidden_low q (e.shown.trans (small_low t))
  · intro _ _ _ _ _ _ _ q j t
    obtain ⟨y,e,_⟩ := q.scope
    exact (e.visible_budget t q.positive).see j
  · intro _ _ _ _ _ _ _ q j
    obtain ⟨y,e,r⟩ := q.scope
    exact ⟨y,e.step j v,r.next (tracks.update v j)⟩

/-! All saved IDs are still in top parts of at most u⁴+2 row axes when it is time to reprice them. -/
def rowsAt (s : State F) (i : Fin p) :=
  (activePairs s.2.1.1 s.2.1.2.2 i).card

theorem histogram (q : Current a A w L s) (i : Fin a.1.2) :
    census s (names a s i) = 2 * rowsAt s i :=
  tally_full q.full i

theorem signs_sum (b : Entry a A w L y s) (t : tracks a y s)
    (i : Fin a.1.2) :
    (rowsAt s i:ℤ) +
      (∑ j ∈ selected a y ∆ selected a s,
        if names a y i = names a y j then color y j.val else 0) =
      rowsAt y i := by
  have m : univ.filter (fun j => j ∈ selected a y ∆ selected a s) =
      selected a y ∆ selected a s := by ext; simp
  conv_lhs => rhs; rw [← m,sum_filter]
  unfold rowsAt activePairs
  have lift (P : Prop) [Decidable P] :
      ((if P then 1 else 0 : ℕ):ℤ) = if P then 1 else 0 := by split <;> simp
  simp only [card_filter,Nat.cast_sum,lift]
  rw [← sum_add_distrib]
  refine sum_congr rfl ?_
  intro j _
  change (if names a s i = names a s j ∧ color s j.val = 1 then (1:ℤ) else 0) +
      (if j ∈ selected a y ∆ selected a s then
        if names a y i = names a y j then color y j.val else 0 else 0) =
    if names a y i = names a y j ∧ color y j.val = 1 then 1 else 0
  simp only [← b.same i j,t j]
  have z : color y j.val = 1 ∨ color y j.val = -1 := by
    unfold color amount
    split <;> simp
  split_ifs <;> omega

theorem row_window (q : InView (exactSurvey F) a s N A w L)
    (i : Fin a.1.2) (m : i ∈ visible a) : census s (names a s i) ≤ a.2.1.1^4 + 2 := by
  obtain ⟨y,b,t⟩ := q.scope
  have u : -1 ≤ ∑ j ∈ selected a y ∆ selected a s,
      if names a y i = names a y j then color y j.val else 0 :=
    gain b.start.full b.tight i
  rw [b.shown] at m
  have l := (small_visible.mp m).2
  have e := signs_sum b t i
  rw [histogram q.toCurrent]
  rw [histogram b.start] at l
  omega

end NR53.Branched.Rescan.Renew
