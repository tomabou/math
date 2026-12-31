import Rank2.Internal.YardChain

/-! One vertex per iteration. If both coordinates are live the split
property gives the same component, so only one insertion is needed. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Round.Yard
open Internal Large Large.Flow
variable {m d k h : ℕ} {i j : Fin m} {K : Type} [Field K] [DecidableEq K]
  {C : Route m} {H : Flat m K} {g : Gauge K} {L : List (Fin m)}
variable {u : Buckets m}

def put (C : Route m) (u : Buckets m) (i : Fin m) : Buckets m :=
  if (i,0) ∈ C.live then add u i (C.root (i,0)).1 else
  if (i,1) ∈ C.live then add u i (C.root (i,1)).1 else u

theorem Ready.put (hu : Ready C L u) (hi : i ∉ L) (hs : C.Split) :
    Ready C (i::L) (Yard.put C u i) := by
  unfold Yard.put
  split
  next he => exact hu.add hi hs (Route.zone_eq.mpr ⟨0,he,rfl⟩)
  next ha =>
    split
    next he => exact hu.add hi hs (Route.zone_eq.mpr ⟨1,he,rfl⟩)
    next hb =>
      refine ⟨hu.linked,fun t j => ?_⟩
      have hd : i ∉ C.zone j := fun h => Route.dead_outside h
        (Route.dead_eq.mpr (by simp [Fin.forall_fin_two,ha,hb]))
      by_cases h : t = i
      · simp [h,hu.mem,hd]
      simp [h,hu.mem]

def place (C : Route m) : List (Fin m) → Buckets m
  | [] => empty m
  | i::l => put C (place C l) i

theorem place_ok (hs : C.Split) (h : L.Nodup) : Ready C L (place C L) := by
  induction L with
  | nil => exact empty_ok _
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp h
    exact (ih hl).put hi hs

def line (u : Buckets m) : List (Fin m) :=
  (List.finRange m).filter fun i => decide (1 ≤ u.first i)

theorem line_nodup (u : Buckets m) : (line u).Nodup :=
  (List.nodup_finRange m).filter _

theorem front_ok (hu : Ready C (List.finRange m) u) :
    u.start = C.zone ∧ (line u).toFinset = C.groups := by
  have h : u.start = C.zone := by
    ext j i
    simp [hu.mem]
  refine ⟨h,?_⟩
  ext j
  simp [line,(hu.linked j).active,h]

end Rank2.Local.Round.Yard
