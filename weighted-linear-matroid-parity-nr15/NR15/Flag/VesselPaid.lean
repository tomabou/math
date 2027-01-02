import NR15.Flag.VesselAct
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Vessel
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m n t i j k l h r o L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x}
    {q q₀ q₁ : Fold.Slot x}
    {s : Fin N → ℤ} {ξ : Mem ℕ} {E : Pullback F N}
    {d : Bool} {ι : Type} {T : ι → ℝ}
    {δ : ℝ} {C : Relay.Solver F}
open Station.Menu

variable {x₀ : Task F} {v₀ : State F} {u : Gift F} {w : Parcel F}
    {y z : ℝ}

theorem paid_asks (C : Relay.Solver F) (h : 0 < δ) : Bill F (asks C δ) := by
  apply Bill.uniform
  intro I a b T r
  choose w y m k g u using r
  have t : Budget T := fun i => (m i).trans (k i)
  have v := ((Cassette.paid_issue C h).paid g).mono k
  exact ((Fixed.var.paid a t).pair ((demandFixed.paid a t).seq v)).thenFixed
    fixed_black t |>.congr u

theorem paid_accepts (h : 0 < δ) : Bill F (accepts (F:=F) δ) := by
  apply Bill.uniform
  intro I a b T r
  choose y m k g u using r
  have t : Budget T := fun i => (m i).trans (k i)
  have v := (Hearth.paid_end h g).mono k
  exact ((Fixed.var.paid a t).pair ((bidFixed.paid a t).seq v)).thenFixed
    fixed_white t |>.congr u

theorem paid_launch (C : Relay.Solver F) (h : 0 < δ) : Bill F (launch C δ) := by
  apply Bill.by_flag (pale (F:=F)) (by circuit) (paid_accepts h) (paid_asks C h)
  intro a b t w
  exact ⟨launch_low w,fun y => by simpa [launch,y] using w,
    fun y => by simpa [launch,y] using w⟩

theorem paid_save {v : ι → Parcel F} (r : ∀ i, size (v i) (T i)) :
    Paid F v (save ∘ v) T := by
  have t : Budget T := fun i => (r i).1.1
  have g : Fixed F (ticket (F:=F)) := by circuit
  have m := (g.paid v t).seq (Cassette.paid (fun i => (r i).1))
  have e : Fixed F (card (F:=F)) := by circuit
  have y := (e.paid v t).seq
    (Chamber.paid_card t (fun i => (r i).2)
      (fun i => (Nat.cast_le.mpr (Nat.le_succ _)).trans (r i).1.2.2.1))
  let f := Fixed.var (F:=F) (X:=Parcel F)
  have z : Fixed F (fun w : Parcel F × Card => amend w.1 w.2) := by circuit
  exact (f.fst.snd.fst.paid v t).pair ((((f.paid v t).pair y).thenFixed z t).pair m)

theorem paid_act (C : Relay.Solver F) (h : 0 < δ) : Bill F (act C δ) := by
  apply Bill.uniform
  intro I a b T r
  choose u e k z using r
  have t : Budget T := fun i => launch_low (e i)
  have g := (Fixed.var.paid a t).pair ((paid_launch C h).paid e)
  exact (g.seq (paid_save k)).congr (fun i => (z i).symm)

end NR15.Flag.Aux.Vessel
