import NR15.Flag.Travel

/-! An individual motion is followed by a maximum tie with the same
marking. Its width may be large, but the resulting tree is strictly
smaller. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Station
open NR53 NR53.Branched NR53.Substitute.Pool NR53.Snapshot
open Consent Finset Tail
variable {F : Type} [Field F] [DecidableEq F] {δ : ℝ}
  {t : Digit.Stage F} {s : Digit.Frame F} {n h : ℕ}
  {G : Locations t.rows (Consent.tree t s).1 (Forest.count (Consent.tree t s)+1)}
  {f : Fin (Forest.count (Consent.tree t s)+1) → ℕ}

local notation "A" => t.array.matrix
local notation "U" => t.read s
local notation "S" => Snapshot.live (t.read s)
local notation "D" => Snapshot.dual (t.read s)
local notation "W" => markedCost t.charge (Snapshot.marks (t.read s))

theorem settled_eq (t : Digit.Stage F) (s : Digit.Frame F) :
    t.read s = settled (t.read s) (t.read s).chosen (t.read s).live (t.read s).dual := by
  change Snapshot.mk _ _ _ _ (t.read s).vertices = _
  rw [Consent.vertices]
  rfl

variable (d : 0 < δ) (a : Sites t s G f) (z : scarce t s = true)
local notation "X" => goal t s (fullPeriod t s)
local notation "V" => t.read (goal t s (fullPeriod t s))
local notation "Y" => t.read (finish d t (goal t s (fullPeriod t s)) true)
local notation "K" => chosen t.pairs (Prod.fst (answer d t X true))
local notation "T" => chosen t.rows (Prod.snd (answer d t X true))

include a z in
theorem wide_move (q : State t X n) :
    Action A t.charge U Y ⟨0,0,0,0,1⟩ ∧ pending Y < pending U := by
  let R := (G.moved (t.read s) f).dual
  have e : (V).dual = R := a.exceptional z
  have w : MaxTie A W (V).dual (U).chosen S K T :=
    q.maximum d a.working.nonempty (all:=true) (.inr rfl)
  obtain ⟨ρ,v,g,o⟩ := Prune.folds t (pivot d t X true)
  change (Y).dual = (V).dual.fold ρ at v
  change (V).dual.Respects T ρ at g
  change ((V).dual.fold ρ).Simple T at o
  rw [e] at v g o w
  have y := a.working.ready.special_with a.forest.fits a.forest.paths a.forest.reduced
    rfl a.choices (a.special.mp z) w g o
  have eq : Y = settled U K T (R.fold ρ) :=
    (settled_eq _ _).trans (congrArg (settled U K T) v)
  rw [eq]
  exact y.2

def units (d : 0 < δ) (t : Digit.Stage F) (s : Digit.Frame F) (h : ℕ) :=
  if hit d t s false then block t s h else if wide t s then h else block t s h


set_option maxHeartbeats 500000 in
theorem after_move (v : Active t s) (c : State t (land t s h) n) :
    ∃ C g, Debit A t.charge h 0 0 U (t.read (finish d t (land t s h) (scarce t s))) C g ∧
      (if scarce t s then h else block t s h) = g + h*C.special := by
  obtain ⟨_,_,a⟩ := v.sites
  unfold land duration at c ⊢
  cases z : scarce t s
  · rw [z,ite_eq_right (by decide : ¬false=true)] at c
    simp only [Bool.false_eq_true,ite_false]
    obtain ⟨C,j,y⟩ := short_debit d a z c h le_rfl
    exact ⟨C,_,j,by rw [y,mul_zero,add_zero]⟩
  · rw [z,ite_eq_left rfl] at c
    simp only [ite_true]
    obtain ⟨x,y⟩ := wide_move d a z c
    have m := (Prefix.start v.ready.valid).more x
    have l : pending (t.read (finish d t X true)) ≤ pending U := Nat.le_of_lt y
    exact ⟨_,_,Debit.silent m l,by simp [Counts.append,Counts.zero]⟩

theorem Trimmed.audit (q : Trimmed t s n) (p : 0 < (S).card)
    (r : t.rows ≤ h*h) (l : t.pairs+h*h ≤ n) :
    ∃ C g, Debit A t.charge h 0 0 U (t.read (step d t s h)) C g ∧
      units d t s h = g + h*C.special := by
  unfold units step
  split
  next e => exact ⟨_,_,q.contract p d e h,by simp [Counts.zero]⟩
  next e =>
    have w : Waiting d t s n := ⟨q,p,Bool.eq_false_iff.mpr e⟩
    have j := after_move d w.prepared (n:=n) (h:=h) (w.after r l)
    rw [read_fresh,show block t (freshen t s) h = block t s h by rfl] at j
    unfold moved movedFrame wide
    exact j

end NR15.Flag.Station

