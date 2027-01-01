import FastLDMI.Audit.Closures.Vacant

/-! Construction at wake time. No later creation of a vacant tag needs
a fresh pass. The page zero column is immutable and may be shared. -/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Lanes
open LDMI Micro Arms.Dag Spool Control FastLDMI.Steps PeakAudit
noncomputable section
variable {n k : ℕ} (w : ℕ) (H : Finset (Fin n))
open Flow
variable (old : Fin n → Option (ℕ × ℕ)) (bits : Fin n → Bool)
  (src : Finset (Fin n))

def readyList : List (Finset (Fin n)) → Evaluation (List (Installed n))
  | [] =>
    let b := install w src old bits
    ⟨[b.value],[.branch,.jump] ++ b.events ++ [.allocate,.store,.store,.jump]⟩
  | h::hs =>
    let b := install w h old bits
    let t := readyList hs
    ⟨b.value::t.value,[.branch,.load,.load,.load,.jump] ++ b.events ++
      [.jump] ++ t.events ++ [.allocate,.store,.store,.jump]⟩

theorem readyList_ok (hs : List (Finset (Fin n))) :
    let r := readyList w old bits src hs
    r.value.map Installed.slots = (PeakAudit.train w old src hs).value ∧
      List.Forall₂ (Primed w) (hs ++ [src]) r.value := by
  induction hs with
  | nil =>
    obtain ⟨a,b,_⟩ := install_ok w src old bits
    refine ⟨?_,.cons b .nil⟩
    simp only [readyList,PeakAudit.train,List.map_cons,List.map_nil,a]
  | cons h hs ih =>
    obtain ⟨a,b,_⟩ := install_ok w h old bits
    obtain ⟨c,d⟩ := ih
    refine ⟨?_,.cons b d⟩
    simp only [readyList,PeakAudit.train,List.map_cons,a,c]

variable {X K : Type} [LinearOrder X] [Fintype X] [Field K] [DecidableEq K]
    {z : Zone (Fin n) X K} {q : Room z.plan.slot}
    {L : Finset (Fin n)} {hs : List (Finset (Fin n))}

theorem wake_bound (A : Fin n → Fin n → K) (μ : List X) (D : Type)
    (v : TrackList z q L hs) (o : z.plan.row = numericOrder n) :
    (readyList w old bits z.sources hs).events.length + PeakAudit.untouched z μ v ≤
      (Hardware.wake z A μ D v).cost := by
  induction v with
  | last =>
    have e := (install_ok w z.sources old bits).2.2
    rw [←o] at e
    simp only [Hardware.wake,PeakAudit.untouched,readyList,List.length_append,List.length_cons,List.length_nil]
    change _ ≤ 1 + 5 + _ + _ + _
    omega
  | @next L H hs b v ih =>
    have e := (install_ok w H old bits).2.2
    rw [←o] at e
    simp only [Hardware.wake,PeakAudit.untouched,readyList,List.length_append,List.length_cons,List.length_nil]
    change _ ≤ _ + 5 + _ + 9 + _ + _
    omega

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Lanes
