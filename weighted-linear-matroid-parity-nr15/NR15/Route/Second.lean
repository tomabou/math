import NR15.Route.Travel

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Route

open NR53 NR53.Snapshot NR53.Branched NR53.Forest NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset NR15.Stairs NR15.Root.Cargo NR15.Tune NR15.Terrain NR15.Ride
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Phase NR53.Substitute.Pool NR15.Boundary NR15.Anchor NR15.Payments
open NR15.Tenure NR15.Ages NR15.Spine
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ : ℝ}
  {t : Stage F} {n d q k j i l m w e : ℕ} {a : Design} {p : Tools F δ}
  {V W : t.Snapshot} {X Y Z K J : Selection t.pairs} {S₀ : Selection t.rows}
  {b : Port.Book F} {h : Pitch} {c : Mem ℕ} {y : Bunch F} {u : Port.Data F}
local notation "R" => radius t
local notation "P" => a.P (radius t)
local notation "H" => a.H (radius t)
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

variable {s r : Row F}
local notation "λ₀" => pitch a t s.w s.d
local notation "V₀" => shadow t s.b K
local notation "X₀" => (Port.view t s.b).chosen
local notation "S₁" => (Port.view t s.b).live
local notation "z₀" => history t s K
local notation "J₀" => index a t s
local notation "B₀" => bid a t s.w


open NR15.Stairs.Concourse
local notation "V₁" => shadow t b J
local notation "X₁" => (Port.view t b).chosen
local notation "k₁" => distance (Port.view t s.b).chosen (Port.view t b).chosen
local notation "l₁" => distance (shadow t s.b K).marks (Port.view t b).marks
local notation "b₀" => bridge p a t s
local notation "z₁" => slide p a t s
local notation "s₁" => middle p a t s
local notation "c₁" => revise a.d 0 1 (bridge p a t s).2.1
local notation "r₁" => s.replace c y b

variable (g : Active a t s S₀ K) (walked : Walked p a t s S₀ K c y b J e)

include g walked

theorem Walked.act :
    let z := hit p a t (r₁)
    let ℓ := fee p a t (r₁)
    admitted p t (λ₀) s.n (B₀) y b ∧ ℓ ≤ 2*s.d ∧
    if z.1 then Anchor.Result t (λ₀) c s.n S₀ y b J z.2 ℓ
    else ℓ = 0 ∧ Boundary.Idle t (V₁) := by
  obtain ⟨_,v⟩ := walked.seat
  obtain ⟨W,L,k,j,op,q,_⟩ := walked.path
  have live : (V₁).live = (V₀).live := q.live.trans op.same.live.symm
  have size : 0 < (V₁).live.card := by rw [live];exact g.pos
  exact g.toPanel.act p v (walked.flow.window g.safe g.phase (by omega) (during ..) (by omega))
    walked.fresh size

theorem Walked.tested (x : Budgeted a t s k l (J₀) e m)
    (r : fee p a t (r₁) ≤ 2*k+2*((2*(H*H))/(λ₀).a)) :
    Tested p a t (r₁) m :=
  ⟨(walked.act g).1,x.share.base,x.share.direct p.pos p.small g.tiny x.edits r⟩

theorem Walked.rest (q : (hit p a t (r₁)).1 = false) :
    ∃ K₂ m, Transfer a t s S₀ K (repeatAt p a t (r₁)) K₂ m ∧
      Crossed p a t s m ∧ Tested p a t (r₁) m := by
  have h := (walked.act g).2.2
  rw [ite_eq_right (by rw [q];decide)] at h
  have bill := billed a t s (k₁) (l₁) (J₀) e
  obtain ⟨W,L,i,j,op,shift,stop⟩ := walked.path
  have adv := op.moved g.phase.past g.rich g.pending shift (stop h.2)
  refine ⟨J,_,?_,walked.cost _ _ _ le_rfl le_rfl bill,walked.tested g bill (by rw [h.1];exact Nat.zero_le _)⟩
  rw [repeatAt,ite_eq_right (by rw [q];decide)]
  exact deliver g walked.well walked.seat.choose_spec adv walked.fresh (walked.spent _ le_rfl) (walked.flow.mono (by omega) le_rfl)


end NR15.Route
