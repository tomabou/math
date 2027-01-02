import NR15.Ride.Done
import NR15.Spine.Finish
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ages


open NR53 NR53.Snapshot NR53.Branched NR53.Forest NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {n d q k j f m h : ℕ} {u : Port.Data F} {x : Digit.Frame F}
  {V W : t.Snapshot} {X Y : Selection t.pairs} {S₀ : Selection t.rows}
open NR15.Spine
variable {i : ℕ} {Z S : Type}

/-- A bound on the number of completed rounds, also usable when a
representation is discarded and its local counter starts over. -/
def Age (t : Stage F) (n f i : ℕ) (V : t.Snapshot) (X : Selection t.pairs) : Prop :=
  ∃ U u B r a l k g, Initial t U u n ∧ On t f U V X B r a l k g ∧ i ≤ g+B.special

theorem Age.start (z : Initial t V u n) (f : ℕ) :
    Age t n f 0 V V.chosen := by
  obtain ⟨e,w⟩ := Port.land z.ready
  have v : V.valid t.array.matrix t.charge := by
    rw [← w]
    exact e.prepared.valid
  exact ⟨_,_,_,_,_,_,_,_,z,.start v,Nat.zero_le _⟩

theorem Age.step (y : Age t n f i V X) (v : Next t f V X W Y m) (s : j ≤ i+1) :
    Age t n f j W Y := by
  obtain ⟨U,c,B,r,a,l,k,g,x,e,b⟩ := y
  obtain ⟨_,_,_,_,_,_,e',h,_⟩ := v U B r a l k g e
  exact ⟨_,_,_,_,_,_,_,_,x,e',s.trans (lt_of_le_of_lt b h)⟩

theorem Age.limit (y : Age t n f i V X) (h : 0 < f) : i < Engine.count n t := by
  obtain ⟨U,c,B,r,a,l,k,g,x,e,b⟩ := y
  obtain ⟨D,p⟩ := x.past
  obtain ⟨w,v⟩ := Port.land x.ready
  have z := initial_bound _ w
  rw [v] at z
  exact lt_of_le_of_lt b (paid_bound _ (Nat.succ_pos _) (radius_bound t).1 h p z x.tiny e).1

theorem Age.tiny (y : Age t n f i V X) : V.live.card ≤ n*radius t := by
  obtain ⟨U,c,B,r,a,l,k,g,x,e,_⟩ := y
  exact (card_le_card e.ledger.history.prefix.account.sub).trans x.tiny


end NR15.Ages
