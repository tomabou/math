import NR15.Boundary.Cycle
import NR15.Spine.Join
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Boundary


open NR53 NR53.Snapshot NR53.Branched NR53.Forest NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {n d q k j f m h : ℕ} {u : Port.Data F} {x : Digit.Frame F}
  {V W : t.Snapshot} {X Y : Selection t.pairs} {S₀ : Selection t.rows}

theorem Same.tight (a : Same t V W) {K : Selection t.pairs} {T : Selection t.rows}
    (y : Tight t.array.matrix (markedCost t.charge W.marks) W.dual W.chosen W.live K T) :
    Tight t.array.matrix (markedCost t.charge V.marks) V.dual V.chosen V.live K T := by
  refine ⟨y.basis,y.sub.trans a.live.symm.subset,?_⟩
  change potential (markedCost t.charge V.marks) V.dual K T - V.amount t.charge = 0
  rw [a.amount,a.marks,a.dual]
  exact y.exactCost

theorem Same.idle (a : Same t V W) (q : Idle t V) : Idle t W :=
  ⟨by rw [← a.live]; exact q.pos,
    fun _ _ y => (q.empty _ _ (a.tight y)).trans a.live⟩

variable {T : I → Stage F} {X₀ : I → Port.Data F} {A : ∀ i, (T i).Snapshot}
  (p : 0 < δ) (r : δ ≤ 1/2) (g : ∀ i, Retry (T i) (A i) (X₀ i) n)

include p r g
theorem run_full :
    Paced F (fun i => Engine.packet (T i) (X₀ i))
      (fun i => refresh p (T i) (X₀ i))
      (fun i => budget δ 7 0 0 (T i)) (fun i => (T i).limit 1) := by
  choose W S₀ v h w using fun i => (g i).commit
  have y := fun i => (w i).frame p (v i)
  have a := (Port.landing (F:=F) p r).pull
    (fun i => ⟨T i,W i,S₀ i,X₀ i,v i⟩)
  have m := paid_short p y (n:=n)
    (fun i => by rw [(Port.land (v i)).2,← (h i).live];exact (g i).tiny)
    (fun i => (wide _ _).trans (g i).special)
  have z := (Port.kickoff (F:=F) p (by decide : 2 ≤ 7) (le_rfl : 1 ≤ 1)).pull
    (fun i => ⟨T i,_,trimmed p (y i)⟩)
  exact (Spine.packet (v:=T) (a:=X₀) a).seq
    ((Spine.packet (v:=T) (a:=fun i => Digit.bare (Port.finish (T i) (X₀ i)))
      (m.mono (fun _ => Spine.budget_le _ (Nat.le_succ _) 0 0))).seq z)


end NR15.Boundary
