import NR53.InitLabPeriodLists
import NR53.TieLabMidChallengeResult
import NR53.TieLabMidObserver
import NR53.LapwingDepositArchive
import NR53.TieLabMidBalance

/-! At the end of a tower the real fibre has at most two coordinates. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
section
open Finset Front Phys Phys.Bands Phys.Bands.Level
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
    {n D d e u r m N t : ℕ} {x : Cabinet F} {h : Pile F} {i j k a b : Fin n}
open Matrix Skew Skew.Hubs Wedge
variable {C : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {s : Fin n → ℤ} {B : Plate F n} {P : FamilyOut F (Fin n)}
variable {H : ℕ}
open Tables
open scoped Classical
open Repair.Actual.Middle

theorem Verified.last_cell (q : Verified x C root s)
    (g : i ∈ cell x (Level.depth x i.val) j) (γ : Fin n → Bool) :
    (Bands.rows γ (cell x (Level.depth x i.val) j)).card ≤ 2 := by
  let L := cell x (Level.depth x i.val) j
  have e : ∀ k ∈ L, root k = root j := by
    obtain ⟨_,_,_,v,_⟩ := q.branch g
    cases v with
    | leaf _ f _ _ _ => exact fun k h => (f k).mp h
    | node _ _ _ w =>
      have t := w.exists_at i g
      rw [past_depth,Nat.sub_self] at t
      omega
  obtain ⟨k,t⟩ : ∃ k : Fin n, ∀ v ∈ L, v ≠ j → v = k := by
    by_cases h : ∃ k ∈ L, k ≠ j
    · obtain ⟨k,m,b⟩ := h
      exact ⟨k,fun v l w => q.pairs v j k (e v l) (e k m) w b⟩
    exact ⟨j,fun v l w => (h ⟨v,l,w⟩).elim⟩
  have w : Bands.rows γ L ⊆ {j,k} := by
    intro v l
    exact mem_insert.mpr (or_iff_not_imp_left.mpr
      (fun h => mem_singleton.mpr (t v (Bands.in_rows.mp l).1 h)))
  exact (card_le_card w).trans ((card_insert_le ..).trans (by simp))

/-! Every coordinate surviving the initial cut has a reachable cell with few row coordinates. -/
theorem Verified.can_see (q : Verified x C root s) (l : r ≤ n)
    (g : inVirtual (tables n r D H x) i.val = false) :
    VisibleAt x (rowBits n r) (8*D) (4*H+2) i := by
  rcases q.split_path D i with ⟨_,_,h⟩|⟨d,j,c,b⟩
  · obtain ⟨j,g⟩ := (q.layer (Level.depth x i.val)).covers i le_rfl
    exact ⟨_,j,g,by omega,(q.last_cell g _).trans (by omega)⟩
  have y := (q.members c b).2.1
  have h := (cut_spec (q.heights i) D).2.1
  rw [y] at h
  have u : ¬ 4*H ≤ branchRows r x d j := by
    intro t
    have e := (in_virtual (D:=D) (H:=H) (i:=i) q l).mpr ⟨j,d,⟨c,t⟩,b⟩
    simp [g] at e
  refine ⟨d,j,b,by omega,?_⟩
  change branchRows r x d j ≤ _
  omega

end

/-! Only the surviving first addresses can trigger changes before the first movement. -/
section
open Finset Matrix Skew Skew.Hubs Wedge Wedge.Recover
open Phys Phys.Reader Phys.Bands.Level Tables Front Ordinary Packing
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {a : Settings} {z : State F}
  {d k N : ℕ} {δ : ℝ}
  {A : Mat F a.1.1 a.1.2} {w : Fin a.1.2 → ℤ} {L : Prices a.1.1 d}
  {τ : Reprice.Task (Ordinary.Name a.1.2 (live a z)) (width z)}
  {C : Matrix (Fin (width z)) (Fin (width z)) F} {s : Fin (width z) → ℤ}
  {T : Fin (width z) → Fin (width z) → F} {board : Flip.Board F}
  {U G : Type} [Fintype U] {D : Family F (Fin (width z)) U}
  {R : Hubs D G} {P : G → FamilyOut F (Fin (width z))}
  {g : Fin (width z) → Prop} {μ : Fin (width z) → Fin (width z)}
  {ι : ↥(live a z) → Fin (width z)} {machine : Stock.Engine F k δ}
open Wedge.Spin Spin.Deferred Spin.Deferred.Ledger
open NR53.Branched.UpperFile
open Recovery.Extract Substitute.Pool
open NR53.Branched.Rescan.Period.Bound Restitch
open Projection
variable {K N₀ : ℕ} {slots : Slim.Start F}
open Renew
variable {c : Fin a.1.2 → ℤ}

theorem fresh_visible {i : Fin a.1.2} (g : a.2.2.1 i.val ≠ fresh a z i.val) :
    i ∈ Rescan.visible a := by
  by_contra h
  have f : a.2.2.2 i.val ≠ true := fun t => h (chosen_iff.mpr t)
  apply g
  unfold fresh
  split
  · rw [Rescan.paint,tab_in _ _ i.isLt,ite_eq_right f]
  rfl

theorem seen_on_entry (q : Current a A w L z) :
    Center.Seen (screened a z) z (fresh (screened a z) z) := by
  obtain ⟨_,_,_,_,v,_⟩ := from_current q
  intro y entries i h
  have b := (screened_iff.mp (fresh_visible (a:=screened a z) (z:=z) (i:=i) h)).2
  have p : inVirtual (entryTables a z) (y.leg (i,false)).val = false := by
    rw [← entries.tip]
    exact b
  refine ⟨false,?_⟩
  rw [Repair.Actual.Middle.row_bits]
  exact v.can_see (sizes q) p

theorem enter_on_start (q : Current a A (markedCost c (Rescan.marked a)) L z)
    (r : Room a z N) (s : Rescan.Light z N) (d : Feed.DepthFit z N)
    (h : observeNow (screened a z) z = true) :
    Center.Enter (screened a z) z (fresh (screened a z) z) N A c L :=
  Center.enter (a:=screened a z) ⟨q.valid,q.full,q.ordered,q.sums,q.rows,q.entry⟩
    ⟨r.row,r.scale,r.span,r.page,r.main⟩ s d h (seen_on_entry q)

end

end NR53.Branched.Rescan.Period
