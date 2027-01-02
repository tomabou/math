import NR15.Jet.Load
import NR15.Bay.Build
import NR15.Ice.Mix
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Jet

open NR53 NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart
open NR53.Substitute.Pool NR15.Flag NR15.Tier NR15.Tier.Market NR15.Cedar Finset
open NR15.Root.High NR15.Flag.Aux.Epoch
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Digit.Stage F} {s y : Digit.Frame F} {u : Ordinary.Answer}
  {b m n h k N M D G H Q g j c : ℕ} {o : Root.Output} {grid : Grid F}
open NR15.Pier NR15.Pier.Item NR15.Root.High.Glide
open NR53.Phys.Reader NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR53.Branched.Rescan.Renew NR53.Wedge NR53.Phase
open NR15.Bay NR53.Repair.Actual.Forest NR53.Phys.Uncut
variable {x : Attempt F c} {Y : Type} {a : I → Y} {T : I → ℝ} {E : I → ℕ}
  {X : I → Attempt F c} {A : ∀ i, Return δ k (X i)}

theorem pairs (x : Attempt F c) : (t₁ x).pairs ≤ fund x := by
  refine le_trans ?_ ((wide_total _).trans (buffer_N (t₁ x)))
  unfold Root.High.wide
  omega

abbrev previous (q : Bay.Run x) :=
  (raw q,(t₁ x).pairs,poi x,alloc x,(ground x).2.2)

variable (q : ∀ i, Bay.Run (X i))
theorem prev_paid :
    Paid F (fun i => previous (q i)) (fun i => (q i).original)
      (fun i => readPrice (X i)) :=
  Ice.adjust (fun i => Veil.match_floor (q i).y (rank₁ (X i))) (fun i => (q i).read)
    (fun i => pairs (X i)) (fun i => poi (X i)) (fun i => alloc (X i))
    (fun i => (ground (X i)).2.2)

abbrev earlier (q : Bay.Run x) := (q.group,alloc x,q.original)

theorem marks_paid :
    Paced F (fun i => earlier (q i)) (fun i => (q i).marked)
      (fun i => (q i).group.measure) (fun i => (q i).group.delay) :=
  Raise.sprint_revise (hot_solves F) (fun i => (q i).trip.floor.smooth)
    (fun i => alloc (X i)) (fun i => (q i).original)

abbrev recent (a : Return δ k x) := (slipsIn a,(t₁ x).pairs,poi x,alloc x,a.q.marked)

variable (A : ∀ i, Return δ k (X i))
theorem mem_paid :
    Paid F (fun i => recent (A i)) (fun i => (A i).memory) (fun i => settling (A i)) := by
  have r := fun i => (A i).read
  have h := paid_settled (fun i => (A i).z.1) (fun i => (A i).q.out.1)
    (m:=fun i => wide₁ (X i)) (U:=fun i => settling (A i))
    (fun i => by obtain ⟨_,j⟩ := (r i).grant;exact j.one) (fun i => (r i).width)
  have d := h.congr (f:= fun i => ((A i).z.1,(A i).table)) (fun i =>
    Prod.ext rfl (Prod.ext rfl (Snow.prices (A i).skin _)))
  have p := Paid.input (F:=F) (a:=fun i => recent (A i)) (T:=fun i => settling (A i))
  exact ((p.fst.seq d).pair p.snd).seq (Snow.adjust (fun i => (A i).skin) r
    (fun i => pairs (X i)) (fun i => poi (X i)) (fun i => alloc (X i))
    (fun i => (A i).q.marked))


end NR15.Jet
