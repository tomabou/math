import Rank2.UniformForest.InspectRemote
import Rank2.OnlineBristle.Indexed

set_option autoImplicit false
namespace Rank2.UniformForest
open Forest Online Circuit Epoch
namespace Inspect

variable {n m p d c t b w k z u a h : ℕ}
    {K : Type} [Field K] [DecidableEq K] {A : Wire}
    {f : Rates} {j : Design m n p} {s : Lane m p}
    {r : Registers A s d n} {q : Meso.Delay.Handler m n p s.delay}
    {y : Sight A s.Y}


/-- Physical enumeration of a dynamic row type. Its logical type and
the ambient address dictionaries may be hidden under a Guard. -/
structure Keys (I : Type) [z : Address I] where
  key : Address I
  correct : key = z
  list : @Listing I key
  cost : @Listing.fee I key list ≤ 32

@[macro_inline] def indexWith {I : Type} [fi : Fintype I]
    [kI : Address I] {Y : Memory m p} {e : I → Line m} {y : Bank A I (Line m)}
    (phys : Unit → Fintype I) (x : Keys I) (C : UniformMM.Config)
    (l : Queue.Layout Y) (k : ℕ) (v : Queue.Columns e)
    (b : ∀ i j, EC (y i j) c a)
    (hc : 65536 ≤ c) (ha : a+160 ≤ c) :
    FF' (OnlineBristle.indexOn C Y e y (Ballot.targets Y k))
      (OnlineBristle.indices Y) c (4100*(m+1)) := by
  let physical := phys ()
  have hf : fi = physical := Subsingleton.elim _ _
  subst fi
  letI := physical
  rw [←x.correct]
  let list := x.list
  have hi := x.cost
  letI : Address I := x.key
  letI : Listing I := list
  exact OnlineBristle.guardedIndex C l k v b (hi.trans (by decide)) hc ha

@[macro_inline] def index (x : Keys s.I) (C : UniformMM.Config)
    (hC : f.panelKit = C) (k : ℕ)
    (v : Background s) (l : Live r c a) (t : Queue.Layout s.Y)
    (hc : 65536 ≤ c) (ha : a+160 ≤ c) :
    FF' (Inspection.indexOn f j r (Ballot.targets s.Y k))
      (OnlineBristle.indices s.Y) c (4100*(m+1)) := by
  unfold Inspection.indexOn
  rw [hC]
  exact indexWith (fun _ => v.finite) x C t k v.columns l.main hc ha

structure Settings (f : Rates) (j : Design m n p) where
  single : Bool
  which : single=j.single
  kit : UniformMM.Config
  same : f.panelKit=kit
  limit : ℕ
  has : j.limit=limit

def cost (t a m : ℕ) := 80*m+9+1 + fee t a*(m+1)+1

@[macro_inline] def branch (u : Settings f j)
    (idx : FF' (Inspection.indexOn f j r (Ballot.targets s.Y u.limit))
      (OnlineBristle.indices s.Y) c (4100*(m+1)))
    (v : Background s) (l : Live r c a)
    (z : Queue.Chart y c b) (P : Projected r y c w)
    (e : OnlineDelay.Access q c t)

    (d : Queue.Flags s.Y (Ballot.targets s.Y u.limit))
    (p₀ : j.single → Panels r y u.limit c w)
    (hc : 2*b+a+w+540 ≤ c) (hh : 2*limit m+8 ≤ c) :
    FF' (Inspection.pollOn f j r q y (Ballot.targets s.Y u.limit))
      (Queue.Vote.view s.Y) c (fee t a*(m+1)) := by
  unfold Inspection.pollOn
  refine FF'.byBit u.single (by rw [u.which]) (fun h => ?_) (fun _ => ?_)
  · exact (single v l z P d (p₀ (u.which ▸ h)) (by omega)).pad
      (Nat.mul_le_mul_right _ (by unfold fee OnlineBristle.toll;omega))
  · exact remote (f:=f) (j:=j) v l z P e u.limit d
      idx hc hh

@[macro_inline] def read (u : Settings f j)
    (idx : FF' (Inspection.indexOn f j r (Ballot.targets s.Y u.limit))
      (OnlineBristle.indices s.Y) c (4100*(m+1)))
    (v : Background s) (l : Live r c a)
    (z : Queue.Chart y c b) (P : Projected r y c w)
    (e : OnlineDelay.Access q c t)
    (p₀ : j.single → Panels r y u.limit c w)
    (hc : 2*b+a+w+540 ≤ c) (hh : 2*limit m+8 ≤ c) :
    FF' (Inspection.poll f j r q y) (Queue.Vote.view s.Y) c (cost t a m) := by
  unfold Inspection.poll
  rw [u.has]
  exact (Queue.runTargets z.layout u.limit c A).play.bind
    (fun d => branch u idx v l z P e d p₀ hc hh)

end Inspect
end Rank2.UniformForest

