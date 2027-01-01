import FastLDMI.Global.Slate.Pointer
import FastLDMI.CellAudit.Memory
import FastLDMI.CellAudit.Origin
import FastLDMI.CellAudit.Trials

/-! A register hit and a miss both have a constant clock independent of either callback. -/

namespace FastLDMI.CellAudit
open Matrix Finset LDMI Global Pulse
open Global.Slate Global.Finder Global.Spoke
open Scan.Machine.Code (visits)
noncomputable section

variable {V W U K : Type}

theorem fixedVisits {n : ℕ} {f : V → ℕ} (h : ∀ i, f i = n) (l : List V) :
    visits f l = l.length * (n+4) := by
  induction l with
  | nil => rw [visits,List.length_nil,Nat.zero_mul]
  | cons i l ih =>
    rw [visits,h,ih,List.length_cons,Nat.succ_mul,add_comm]

theorem lookup_time (R : Register V W K) (u : Cell V K) (s : V → ℕ) (i : V) :
    (atHead R u s i).time = 16 := by
  simp only [atHead,bind_time,bind_val,Pulse.read,Slate.find,Pulse.cases]
  cases R i (s i) <;> rfl

variable [DecidableEq V]

theorem seed_time (v : Axis V) (q : V → ℤ) (y : V) :
    (newborn K v q y).time = 14 + v.len*11 := by
  simp only [newborn,bind_time,mkCell,ref_time,Pulse.tab]
  have h (i : V) : ((equal v i y) >>= fun b =>
      test b (fun _ => ref (0:ℕ)) (fun _ => ref 1)).time = 7 := by
    simp only [bind_time,equal,test_time,ref_time,ite_self]
  simp only [bind_time] at h
  rw [fixedVisits h]
  unfold Axis.len
  omega

theorem expose_time (v : Axis V) (q : V → ℤ) (y : V) (s : V → ℕ) (R : Register V W K) :
    (Slate.load v q y s R).time = 19 + v.len*31 := by
  rw [Slate.load,bind_time,seed_time,Pulse.tab]
  simp only [fixedVisits (lookup_time R _ s),Axis.len]
  omega

end
end FastLDMI.CellAudit

/-! All costs up to returning the uncalled handles. The two other scans are on ordinary data. -/

namespace FastLDMI.CellAudit
open Matrix Finset LDMI Global Pulse
open Global.Slate Global.Finder Global.Spoke
noncomputable section

variable {V W K : Type} [DecidableEq V]
open Global.Passage

def lookupCost (q : Device V W) (X : Arbor.Store V K) (x : Cache.Memory V W K) :=
  28+(Cache.face q x.2.2.2.1).time+(Slate.number q.c.v q.c.v.indices X.m).time+
    (19+q.c.v.len*31)

theorem readout_time (q : Device V W) (X : Arbor.Store V K)
    (x : Cache.Memory V W K) (y : V) :
    (Cache.readout q y X x).time = lookupCost q X x := by
  simp only [Cache.readout,bind_time,Pulse.fst,Pulse.snd,ref_time,ref_val,
    Pulse.join,expose_time,lookupCost]
  omega

open LDMI.Check Global.Cache

variable {T I : Type} {n : ℕ}

theorem take_time (x : Dock T I K n) : (take n (stored x)).time = 20 := by
  simp only [take,Pulse.cases,Cache.stored]
  rw [(Pulse.branch_yes (rfl : n=n)).2]
  simp only [Cache.same,Pulse.bind_time,Pulse.both,Pulse.le,Pulse.test_time,Pulse.ref_time,ite_self]

variable [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [Field K] [DecidableEq K]

theorem present_time (r : Rig T I K n) (X : Arbor.Store (Axes T I) K)
    (x : Dock T I K n) (arg : Finset T × ℕ × ℕ) :
    (r.present X x arg).time = 28+r.plan.time+lookupCost r.device X x := by
  simp only [Rig.present,bind_time,(r.run _).2,Pulse.fst,Pulse.snd,Pulse.join,readout_time]
  omega

theorem prepare_time (r : Rig T I K n) (X : Arbor.Store (Axes T I) K)
    (x : Dock T I K n) (arg : Finset T × ℕ × ℕ) :
    (r.prepare (X,stored x,arg)).time = 66+r.plan.time+lookupCost r.device X x := by
  simp only [Rig.prepare,bind_time,Pulse.fst,Pulse.snd,(take_ok _).1,
    Pulse.cases,ref_time,take_time,present_time]
  omega

end
end FastLDMI.CellAudit

/-! The demanded table on a reachable slot. Preparation inspects no callback output. -/

namespace FastLDMI.CellAudit
open Matrix Finset LDMI LDMI.Check Global Global.Cache Pulse
noncomputable section

variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
  [Field K] [DecidableEq K] {n : ℕ} {r : Rig T I K n} {G : Cargo T I K}

theorem Presented.exact {p : Finder.Plate.Process T I K}
    {X : Arbor.Store (Axes T I) K} {arg : Finset T × ℕ × ℕ}
    {o : Marked.Answer T I} {t : ℕ}
    (u : Presented r p (X,G,arg) o t) :
    ∃ (x : Dock T I K n) (v : Rig.Exposed T I K) (j : ℕ),
      G = stored x ∧ v = (r.present X x arg).val ∧
      (∀ i, Derived r.solver (Aux T I n) (v.2.2.1 i)) ∧
      p v o j ∧ t = 73 + r.plan.time + lookupCost r.device X x + j := by
  obtain ⟨s,v,j,e,g,k,a⟩ := u
  change Kept r G at s
  rcases s with rfl | ⟨x,rfl,_⟩
  · contradiction
  refine ⟨x,v,j,rfl,?_,g.handles,k,?_⟩
  · simp only [Rig.prepare,bind_val,Pulse.fst,Pulse.snd,(take_ok _).1,
      Pulse.cases,ref_val,Option.some.injEq] at e
    exact e.symm
  rw [a,prepare_time]
  omega

end
end FastLDMI.CellAudit
