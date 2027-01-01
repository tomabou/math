import FastLDMI.Blocking.Pipe.Tree.ShiftRun

/-! Each ordinary occupied label requests a disjoint group containing a selected physical vertex. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
  {θ : MM.Kernels}
open Group Archive
variable {p quota : ℕ} {g : Index d → Index d} {A B : Sq K d.capacity}
    {S T P H R U : SetOf d} {s : Sheet d.capacity} {f : Forecast d.capacity K}
    {bal : Curve.Balanced d} {c₀ : Archive.Context d K} {m₀ : Archive.State d K}
    {axis : Axis (Index d)} {z₀ z₁ : Physical d.capacity K} {ll rr : List (Group d.capacity K)}
    {r₁ : Authority d.capacity K} {u v i j : Index d}

variable {y y₁ : Chest d K} {z : PacketInput d K} {D₀ : Table d.capacity K}
    {F₀ : SetOf d} {X : Group d.capacity K} {items : List (Record d.capacity K)}

variable {ans : Answer d K} {report : Result (Answer d K)} {move move₁ : Movement d K}
    {parcel : Extract d.capacity K} {m₁ : Archive.State d K} {pkt : Physical.Packet K d.capacity}
    {pay₀ : (packet y s f).Log (current (packet y s f))}

theorem labels_price {jobs : List (RequestArm N K)} {T : Finset (Fin N)}
    (d : Separate jobs) (h : ∀ j ∈ jobs, (j.group.site.zone ∩ T).Nonempty) :
    jobs.length ≤ (jobZones jobs ∩ T).card := by
  induction jobs with
  | nil => exact Nat.zero_le _
  | cons j jobs ih =>
    have b := ih (List.pairwise_cons.mp d).2 (fun _ r => h _ (.tail _ r))
    have e := card_pos.mpr (h j (.head _))
    have t := d.head.mono (inter_subset_left (s₂:=T)) (inter_subset_left (s₂:=T))
    rw [List.length_cons,jobZones_cons,union_inter_distrib_right,card_union_of_disjoint t]
    omega

theorem Drawn.labels {l₀ r₀ : Index d → K}
    (h : Drawn g A S ll X u v D₀ l₀ r₀ P i j)
    (q : Queue g A B k p d.globalRank b (occupied ll S P u v i j)
      pkt z₀ z₁ (demands P ll)) :
    P.card ≤ 3 * (occupied ll S P u v i j).card := by
  have a := (labels_price (T:=occupied ll S P u v i j) q.pieces
    (fun _ m => (q.ready _ m).hit)).trans (card_le_card inter_subset_right)
  have e := List.toFinset_card_of_nodup q.unique
  rw [h.keys,List.length_map] at e
  have v := card_sdiff_add_card_inter P S
  rw [h.terms,card_pair h.two] at v
  have w := card_pos.mpr h.occupation
  omega

end
end FastLDMI.Blocking.Tree
