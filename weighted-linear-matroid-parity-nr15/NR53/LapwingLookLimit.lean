import NR53.LapwingDepositArchive
import NR53.InitLabPeriodOrigins
import NR53.InitLabPeriodBroadCap

/-! Taking suffixes of kept piles adds at most one record per coordinate. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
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

theorem saved_mass (b : Tables) (z : State F) :
    Collect.mass (width z) (Roll.layer (Hidden.keep b (cabinet z))) ≤
      Branched.branches z.2.1.1 + width z := by
  let x := cabinet z
  have e (i : Fin (width z)) :
      Collect.scoreAt (Roll.layer (Hidden.keep b x)) i ≤
        Collect.scoreAt (Roll.layer x) i + 1 := by
    change Pile.leads ((Hidden.keep b x).2 i.val) i.val _ ≤ Pile.leads (x.2 i.val) i.val _ + 1
    rw [show (Hidden.keep b x).2 i.val = Hidden.partAt b x i.val from tab_in _ _ i.isLt]
    have k (w : Pile F) (j : ℕ) (f : w.2.1 ≤ (x.2 i.val).2.1) (g : w.2.2 = (x.2 i.val).2.2) :
        Pile.leads w i.val j ≤ Pile.leads (x.2 i.val) i.val (x.1.1.1.1.2.1 i.val) + 1 := by
      have m := leads_budget (x.2 i.val) w w.2.1 i.val j (x.1.1.1.1.2.1 i.val)
        f (fun a _ => congrFun g.symm a)
      simpa using m
    rw [Hidden.partAt]
    split
    · unfold Pile.sliceAt
      split
      · exact k _ _ le_rfl rfl
      exact k _ _ (Nat.sub_le ..) rfl
    rw [Pile.no_lead (by rfl)]
    exact Nat.zero_le _
  have c := sum_le_sum (s:=univ) (fun i _ => e i)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at c
  exact c

/-! Normalize once at entry to bound the total number of stored lower records. -/
theorem mass_on_entry (q : Current a A w L z) (r : Room a z N) :
    Collect.mass (width (Broad.clean a z))
      (Roll.layer (Hidden.keep (entryTables a (Broad.clean a z)) (cabinet (Broad.clean a z)))) ≤ N := by
  have h : Branched.branches (Broad.clean a z).2.1.1 ≤ 10*width z :=
    (Restart.resumed_branches (Broad.plain a z)).trans (q.full.tenfold q.ordered)
  have t := (Broad.after q).2.2
  have g := r.span
  exact (saved_mass ..).trans (by omega)

end NR53.Branched.Rescan.Period
