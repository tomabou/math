import Rank2.Forest.Dispatch
import Rank2.Forest.QuotaCount
import Rank2.Forest.SecondScan
import Rank2.Forest.Projected

/-! Creating all persistent discrepancy records at a dense boundary. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Archive
open Internal Circuit PairScan
open scoped Classical

variable {m p h : ℕ} {K : Type} [Field K] [DecidableEq K]
    {O : Memory m p} {C : Mid m K} {R : EntryTable m p K}
    {v u : Probe p K} {l : Positions O}
    {A : Wire} {g : Gauge K} {x : A K} {s : Sight A O}

def construct (s : Sight A O) : Select A (Archive O) :=
  let z := Forecast.project O.cover s.middle s.rows
  (listAll O s.current z).bind fun l =>
  (retainCounted l).bind fun q =>
  (sendAt s l q).bind fun f =>
  (gather s z).bind fun r => .label ⟨r,q,f⟩

def budget (m : ℕ) :=
  m*(m*(4*(4*20+7))) + (m*(8*m+16) + (m*Sight.work m 4 + m*secondPrice m 4 20 (m*2)))

def height (h : ℕ) :=
  max (4*(4*h+7)+7) (max (Sight.peak h) (max (4*h+7) (Sight.peak h)))

omit [DecidableEq K] in
theorem produced {f : Assign l} {r : Fin m → Option (Ticket O)}
    (hl : Listed O C (R*v) l) (hf : ∀ i j, Accept C R v i j.val (f i j))
    (hr : ∀ i, Observed O C R v id i (r i)) :
    (Archive.mk r (quota l) f).Full C R v ∧ (Archive.mk r (quota l) f).Valid C R v := by
  refine ⟨⟨?_,hl.partners⟩,⟨?_,hf⟩⟩
  · intro i _ he
    have hh := hr i
    rw [show r i = none from he] at hh
    exact hh
  · intro i t he
    have hh := hr i
    rw [show r i = some t from he] at hh
    exact hh

theorem constructed (hs : s.Ready g x C R v u 4 h) :
    Selects g (construct s) x (fun a => a.Full C R v ∧ a.Valid C R v)
      (budget m) (height h) := by
  have hz := Forecast.projected hs.prepared.valid hs.table hs.mid
  have hl := listed (O := O) (hs.live.weaken (by decide : 4 ≤ 20)
      (show h ≤ 4*h+7 by omega)) hz
  unfold construct budget height
  refine hl.bind ?_
  intro l ht
  refine ((retained_counted g x l).bind (v:=m*Sight.work m 4 + m*secondPrice m 4 20 (m*2))
    (b:=max (Sight.peak h) (max (4*h+7) (Sight.peak h))) ?_).weaken le_rfl
    (max_le (Nat.zero_le _) le_rfl)
  rintro _ rfl
  refine (sent hs ht).bind ?_
  intro f hf
  exact (gathered hs hz).map fun r hr => produced ht hf hr

end Rank2.Forest.Archive
