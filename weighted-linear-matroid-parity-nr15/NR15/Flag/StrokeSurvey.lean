import NR15.Flag.GlassArmed
import NR15.Flag.Conveyor

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Window
open NR53 Finset Matrix Skew Skew.Hubs Wedge Front Phys Phys.Uncut
open Forest Phase Locations Graph
variable {F : Type} [Field F] [DecidableEq F] {δ : ℝ}

structure Cued (x : Job F) (v : RankedGrid F) (K N s : ℕ) : Prop where
  trial : ∀ M, Extra.LayerPrepared (axes x.2) (Events.trial x M) v
  fit : Padding (rows x.2) (axes x.2) K N s
  room : rows x.2+1+x.1.1.1 ≤ K

section
variable {I : Type*} {X : I → Job F} {V : I → RankedGrid F} {T : I → ℝ}
  {K₁ N₁ s₁ M₁ : I → ℕ} {x : Job F}
variable (e : ∀ i, Cued (X i) (V i) (K₁ i) (N₁ i) (s₁ i))

include e

set_option maxHeartbeats 800000 in
theorem paid_reports_layer (d : 0 < δ) :
    Paid F (fun i => ticket (X i) (V i) (K₁ i) (N₁ i) (s₁ i) (M₁ i))
      (fun i => reports (X i) (M₁ i))
      (fun i => fee δ (X i) (K₁ i) (N₁ i) (s₁ i) (M₁ i)) := by
  let a := fun i => ticket (X i) (V i) (K₁ i) (N₁ i) (s₁ i) (M₁ i)
  let t := fun i => work (X i)
  have x := Paid.input (a:=a) (F:=F) (T:=t)
  have y := x.fst.seq (paid_data X M₁)
  have n := x.fst.fst.snd.fst.fst.fst.fst.fst
  have k := x.snd.fst.pair (n.pair x.snd.snd.fst)
  have l := (k.pair (y.fst.pair x.snd.snd.snd)).pair y.snd
  have w := Extra.paid_verdict_layer (K₅:=K₁) (N₅:=N₁) (s₅:=s₁) d
    (fun i => (e i).trial (M₁ i)) (fun i => (e i).fit) (fun i => (e i).room)
    (fun i => 4*M₁ i)
  exact (l.mono (fun i => work_le δ (X i) (K₁ i) (N₁ i) (s₁ i) (M₁ i))).seq
    (w.mono (fun i => le_add_of_nonneg_left ((readyWork X).budget.nonneg i)))

theorem paid_measure_layer (d : 0 < δ) :
    Paid F (fun i => ticket (X i) (V i) (K₁ i) (N₁ i) (s₁ i) (M₁ i))
      (fun i => measure (X i) (M₁ i))
      (fun i => fee δ (X i) (K₁ i) (N₁ i) (s₁ i) (M₁ i)) := by
  have h := fun i => work_le δ (X i) (K₁ i) (N₁ i) (s₁ i) (M₁ i)
  have q := readyWork X
  have y := Paid.input (F:=F) (a:=fun i => ticket (X i) (V i) (K₁ i) (N₁ i) (s₁ i) (M₁ i))
    (T:=fun i => fee δ (X i) (K₁ i) (N₁ i) (s₁ i) (M₁ i))
  have c := (y.fst.seq ((paid_capPlan (fun i => parts (X i)) M₁).mono h)).pair (paid_reports_layer e d)
  have l := paid_table (F:=F) (x:=fun i => (X i).1) (y:=fun i => planTo (X i).1 (M₁ i))
    (s:=fun i => reports (X i) (M₁ i)) q (fun i => by unfold spanTree;omega)
    (fun i => plan_small _ _)
  exact (y.fst.fst.fst.pair c).seq (l.mono h)

end
end NR53.Branched.Window
