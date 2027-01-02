import NR15.Route.Start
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
set_option maxHeartbeats 2100000
set_option maxRecDepth 5000

open NR15.Stairs.Gangway
variable {ts : ι → Stage F} {us : ι → Port.Data F} {vs : ∀ i, (ts i).Snapshot}

def birth (a : Design) (t : Stage F) (u : Port.Data F) : Code F :=
  let w := (Port.view t u.2).live.card
  let z := enter a t w u
  (w,u.1.2.2.1.width,z.1,0,Ages.fresh,z.2,u.2)

def CanStart (a : Design) (t : Stage F) (u : Port.Data F) :=
  Enabled a t (Port.view t u.2).live.card u

theorem Startable.enabled (g : Startable a t V u) (h : (new t V).wide) :
    CanStart a t u := by
  obtain ⟨S₀,r,o,c,m⟩ := g.data
  unfold CanStart
  rw [g.view]
  exact (Gangway.activate (a:=a) r o c m rfl g.tiny h).1

theorem Startable.born (g : Startable a t V u) (h : (new t V).wide) :
    ∃ s : Row F, ∃ S₀ K, birth a t u = s.pack ∧ new t V = history t s K ∧
      Condition a t s S₀ K ∧ s.y.2.2 = Stack.empty := by
  obtain ⟨S₀,r,o,c,m⟩ := g.data
  obtain ⟨_,view,dim,floor,small,empty,nz,task,seat⟩ :=
    Gangway.activate (a:=a) r o c m rfl g.tiny h
  let z := enter a t V.live.card u
  let s : Row F := ⟨V.live.card,u.1.2.2.1.width,z.1,0,Ages.fresh,z.2,u.2,nz⟩
  have positive : 0 < V.live.card := lt_of_le_of_lt (Nat.zero_le _) h
  have left : S₀.Nonempty := (card_pos.mp positive).mono (Gangway.admit r).2.2
  have fresh : Stack.Safe a.d 0 z.2.2.2 := by
    have ht : z.2.2.2 = Stack.empty := empty
    rw [ht]
    exact Stack.Safe.empty ..
  refine ⟨s,S₀,V.chosen,?_,?_,⟨⟨floor,dim,small,left⟩,g.well,⟨task,seat⟩,fresh⟩,empty⟩
  · unfold birth
    rw [view]
    rfl
  change new t V = ⟨Ride.shadow t u.2 V.chosen,(Port.view t u.2).chosen,V.live.card,0,Ages.fresh⟩
  unfold Ride.shadow
  rw [view]
  rfl

end NR15.Route
