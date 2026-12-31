import NR53.AxleAlone
import NR53.StrandBallot
import NR53.StrandDisplay
import NR53.ReserveReport

/-! Choose the actual pivot from the old one even when it is the only supported coordinate. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Strand
open Front OrderTree Splice Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ} {d : Ids}
variable {H : ℕ} {a : Strip F} {b : Fin n → Fin n} {l₁ : Union.Links}
open Skew.Hubs.Strand
variable {hub seen key : Mem ℕ} {win : Mem ℕ × Mem ℕ × Mem ℕ × Mem ℕ}
open Skew Skew.Hubs
variable {U H₀ : Type} [Fintype H₀] [Fintype U] {D : Family F (Fin n) U}
  {R : Hubs D H₀} {E : R.Resolution} {M : Table F H₀ (Fin n)}
  {L : Posted F (Fin n)} {x y : Fin n}
  {z : MapData F} {g : Guide E}
variable {k₀ : H₀}

def nominee (z : Tally) (j k : ℕ) :=
  if choose z k = 0 then j else choose z k - 1

theorem Aligned.still (p : Aligned L a d key)
    (e : ¬Endpoint L x) (hub seen : Mem ℕ) :
    choose (answers a d key hub seen) (key x.val) = 0 := by
  have z (ok : Mem Bool) : tally key ok d (key x.val) = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro t
    obtain ⟨i,f,_,r,_⟩ := (tally_gt ..).mp t
    obtain ⟨j,rfl,q⟩ := (p.entries i).mp f
    exact e ((p.names.endpoints (i:=j) (j:=x) r).mp q)
  simp [choose,answers,Front.winner,z]

theorem Aligned.nominee_eq (p : Aligned L a d key)
    (s : Sealed E M L) (v : E.Visible) (sp : Guide.Sparse L)
    (r : Shows z g) (w : InputOK R z.1)
    (h : (M k₀).wide) :
    nominee (answers a d key z.1.2.1 (seenRow z))
      (M k₀).pin.val (key (M k₀).pin.val) = (r.rep w k₀).val := by
  let j := r.rep w k₀
  have m := s.board.large _ h
  have t : E.row k₀ j ≠ 0 := r.nonzero w m
  have l : key j.val = key (M k₀).pin.val := p.names.elected_key s v h t
  by_cases o : Endpoint L j
  · have f := p.names.find_free s.toLedger m t
    have t₁ := E.atom t
    have e : r.rep w (R.ofAxis j) = r.rep w k₀ := by
      apply Fin.ext
      rw [r.rep_val w _ ((E.same t₁).mp m),r.rep_val w _ m,g.group.mpr t₁]
    rw [nominee,← l,p.identify o f s v sp r w,e]
    simp
  have g₁ : j = (M k₀).pin := p.names.alone o l
  rw [nominee,← l,p.still o,ite_eq_left rfl,← g₁]

/-! Reconstruct the final lookup card using the old pivot, the sparse ballot and a single row of the hub map. -/
def ticket (hub : ℕ) (q : Header) (j : ℕ) : Front.Card F :=
  ((if q.2.2 then j else hub,if q.2.1 = 0 then 0 else 1,q.2.2),0,0,0)

def election (z : Tally) (key : Mem ℕ) (j : ℕ) := nominee z j (key j)

theorem Aligned.lookup_eq (p : Aligned L a d key)
    (s : Sealed E M L) (v : E.Visible) (sp : Guide.Sparse L)
    (r : Shows z (s.guide v)) (w : InputOK R z.1) (i : Fin n) :
    let b := lookup z.1 z.2 i.val
    let c := answers a d key z.1.2.1 (seenRow z)
    ticket (z.1.2.1 i.val) b.1 (election c key b.1.1) =
      lookup (reselect z).1 (reselect z).2 i.val := by
  classical
  let k := R.ofAxis i
  have u : (lookup z.1 z.2 i.val).1.2.1 = 0 ↔ E.dark k := by
    rw [← (s.guide v).waits i,← r.speed]
    by_cases q : (lookup z.1 z.2 i.val).1.2.1 = 0
    · exact iff_of_true q (ite_eq_left q)
    exact iff_of_false q (by unfold rateAt;rw [ite_eq_right q];split_ifs <;> decide)
  have u₁ : (if (lookup z.1 z.2 i.val).1.2.1 = 0 then 0 else 1) =
      (if E.dark k then (0:ℕ) else 1) := if_congr u rfl rfl
  have t : (lookup z.1 z.2 i.val).1.2.2 = decide (E.full k) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact r.full i
  have e : (lookup z.1 z.2 i.val).1.1 = (M k).pin.val := r.pin i
  dsimp only [ticket,election]
  rw [r.card_at w,w.hub,e,t,u₁]
  by_cases h : E.full k
  · rw [p.nominee_eq s v sp r w ((s.status v).mpr h)]
    simp only [k] at h ⊢
    simp [Guide.point,Shows.picked,h]
  simp only [k] at h ⊢
  simp [Guide.point,Shows.picked,h]

/-! An arbitrary final lookup is an uncopied office report. The current header selects the label for the component ballot. -/
section
variable {o : Office F} {v : Delayed.Desk F H₀ (Fin n)}

def electedAt (z : Display F) (o : Office F) (i : ℕ) : Front.Card F :=
  let r := Reserve.card o z.1.2 i
  let key := Union.find z.2.1 z.1.2
  ticket (o.1.1.1.2.1 i) r (election z.2.2 key r.1)

theorem report_eq (p : Implements R o H v) (i : Fin n) :
    report o H i.val = lookup (finalDesk o H).1 (finalDesk o H).2 i.val := by
  rw [p.at_hub,report,boss,p.card_eq]
  rfl

theorem aligned_elected {z : Display F}
    (p : Implements R o z.1.2 v) (s : Delayed.Closed E v.M v.L v.order)
    (vis : E.Visible) (i : Fin n)
    (h : Aligned v.L z.1.1 d (Union.find z.2.1 z.1.2))
    (q : z.2.2 = answers z.1.1 d (Union.find z.2.1 z.1.2)
      o.1.1.1.2.1 (seenRow (finalDesk o z.1.2))) :
    electedAt z o i.val =
      lookup (reselect (finalDesk o z.1.2)).1 (reselect (finalDesk o z.1.2)).2 i.val := by
  have t := h.lookup_eq s.sealed vis s.sparse (p.shows s vis) p.writes.data i
  dsimp only at t
  rw [← report_eq p] at t
  unfold electedAt
  rw [q]
  exact t

end

end NR53.Reserve.Strand
