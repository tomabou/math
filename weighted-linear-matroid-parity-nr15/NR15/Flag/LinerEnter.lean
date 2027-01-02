import NR15.Flag.LinerStart
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Vessel.Liner
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR53.Phys.Drain NR53.Skew NR53.Wedge.Recover
open NR53.Branched.Rescan.Period
open Station.Menu Ridge
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type} {T : ι → ℝ}

variable (x : ι → Request F)
    (v : ∀ i, Ready (x i) (T i))
include v

theorem paid_front : Paid F x (front ∘ x) T := by
  have b : Budget T := fun i => (v i).trial.one
  have r := (Fixed.var (F:=F)).paid x b
  choose u m c using (fun i => (v i).width)
  let U := fun i => (u i:ℝ)+1
  have g : Budget U := fun i => le_add_of_nonneg_left (by positivity)
  have p := paid_survey x v
  have h := p.seq (Sail.listing_paid b g m (fun i => le_add_of_nonneg_right zero_le_one) c)
  exact (p.pair r.fst.snd.fst).pair (h.pair r.fst.snd.snd)

theorem paid_enter : Paid F x (enter ∘ x) T := by
  have b : Budget T := fun i => (v i).trial.one
  have r := (Fixed.var (F:=F)).paid x b
  have m := paid_request x v
  have h := m.seq (Splice.paid _ (fun i => (v i).trial))
  have w := m.snd.fst.snd
  have goal₀ := h.fst.pair (w.pair h.snd.fst)
  have init := (Cassette.fixed (F:=F)).paid x b
  have history := ((init.fst.fst.pair (init.fst.snd.fst.pair w)).pair init.snd)
  have num : Fixed F (fun u : Wharf.Form F => Wharf.beginAt u.2) := by circuit
  have e := m.snd.snd.fst.thenFixed num b
  have ready := ((Fixed.int 0).paid (F:=F) x b).pair (e.pair (paid_packet x v))
  have start := r.fst.fst.fst.snd.snd.fst.pair
    (r.snd.fst.pair (h.snd.snd.pair ready))
  exact goal₀.pair ((paid_front x v).pair (start.pair history))

end NR15.Flag.Aux.Vessel.Liner
