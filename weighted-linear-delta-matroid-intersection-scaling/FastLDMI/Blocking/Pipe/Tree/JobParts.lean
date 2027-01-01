import FastLDMI.Blocking.Pipe.Tree.Obligation

/-! Disjointness of the demand interiors and the idle groups. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
  {θ : MM.Kernels} {u v : Fin N} {A B : Sq K N} {S P T R U H : Finset (Fin N)}

variable {X Y : Group N K} {stack list₀ : List (Group N K)}
  {g : Fin N → Fin N} {z₀ z₁ : Physical N K} {p₀ : Fin N → K} {F : TF.Book (Fin N) K n}
  {axis : Axis (Fin N)}

open Group

variable {lo hi p r₀ : ℕ} {D E : List (Zone N K)} {ll rr : List (Group N K)}
  {W : Zone N K} {z₂ : Physical N K}

variable {i j : Fin N} {F : Table N K} {l₀ r₀ : Fin N → K}
  {a₀ : RequestArm N K} {as₀ bs₀ : List (RequestArm N K)}
  {xs ys zs : List (Fin N)}

variable {pkt : Physical.Packet K N} {D₀ : Finset (Fin N)} {B₁ B₂ : Sq K N}
  {Z : Table N K}

theorem Placed.disjoint_zone (x : Placed p b ll) (m : March g A S (sites ll) T)
    (a : X ∈ ll) (c : Y ∈ ll) (w : X ≠ Y) : Disjoint X.site.zone Y.site.zone := by
  rcases x.compare a c with e|e|e
  · contradiction
  · exact (x.contact m a c (Nat.succ_lt_succ (X.positive.trans_le e))).disjoint
  exact (x.contact m c a (Nat.succ_lt_succ (Y.positive.trans_le e))).disjoint.symm

def jobZones (jobs : List (RequestArm N K)) := zones (jobs.map RequestArm.group)
def jobStake (jobs : List (RequestArm N K)) := reserve (jobs.map RequestArm.group)

theorem mem_jobs : u ∈ jobZones as₀ ↔ ∃ a ∈ as₀, u ∈ a.group.site.zone := by
  simp [jobZones,mem_zones]

theorem Placed.idle_job (x : Placed p b ll) (m : March g A S (sites ll) T)
    (a : Y ∈ idle P ll) : Disjoint Y.site.zone (jobZones (demands P ll)) := by
  obtain ⟨y,d⟩ := mem_idle.mp a
  apply disjoint_left.mpr
  intro i h v
  obtain ⟨a,t,q⟩ := mem_jobs.mp v
  obtain ⟨z,p',r⟩ := demand_info t
  exact disjoint_left.mp (x.disjoint_zone m y z (fun e =>
    disjoint_left.mp d p' (e.symm ▸ r))) h q

theorem Placed.pieces (x : Placed p b ll) (m : March g A S (sites ll) T) (P : Finset (Fin N)) :
    (demands P ll).Pairwise fun a r => Disjoint a.group.site.zone r.group.site.zone := by
  have q := (demand_sub P ll).nodup (by simpa using x.nodup)
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map] at q
  exact q.imp_of_mem fun e w t => x.disjoint_zone m (demand_info e).1 (demand_info w).1 t

end
end FastLDMI.Blocking.Tree
