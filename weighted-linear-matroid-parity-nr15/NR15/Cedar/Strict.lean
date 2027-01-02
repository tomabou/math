import NR15.Cedar.Recast
import NR15.Cedar.Result
import NR15.Cedar.Report
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cedar

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Phys.Reader.Collect NR53.Branched
open NR53.Branched.Refill NR53.Branched.Restart NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open NR53.Wedge.Spin NR15.Vote
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {t : Replace.Packet F} {π s q : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}
  {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
  {c : Mem F} {e : Fin m ↪ Fin n}
  {y : Refill.File F} {pack : Package F}

theorem dist_refold {U : Copy F} {s : Postorder.Split.Table}
    (h : ∀ [NeZero (clean (package U)).1.width],
      Distinct (clean (package U)).1.width (clean (package U)).1.tape) :
    ∀ [NeZero (refolded U s).1.width], Distinct (refolded U s).1.width (refolded U s).1.tape := by
  rw [refolded_eq]
  intro d
  exact @h d

set_option maxHeartbeats 1500000 in
theorem unique_renewed (a₀ : Branched.Full A w L J S l (z,x,v) d₀) (b₀ : anchored z)
    (c₀ : Masks u J S) (e₀ : Tight A w L J S J S) :
    Cedar.Unique (resume (sheet r p z v l u x)).1.1 := by
  let Y := sheet r p z v l u x
  let m := rejoin (along Y)
  have f := (resumes a₀ b₀ c₀ e₀).2.1
  have c := refold (U:=copy (sent Y)) (s:=clips Y) (certify a₀ c₀ e₀)
  have g : ∀ [NeZero m.1.width], Distinct m.1.width m.1.tape :=
    by
      intro d
      letI : NeZero (refolded (copy (sent Y)) (clips Y)).1.width := d
      apply dist_refold (U:=copy (sent Y)) (s:=clips Y)
      intro h
      letI : NeZero (refresh (sent (sheet r p z v l u x))).1.width := h
      exact dist_reset a₀ b₀ c₀ e₀
  exact dist_archive (y:=m.1) (v:=m.2.1) (c:=m.2.2) f (Rounds.summed_after m) c g


end NR15.Cedar
