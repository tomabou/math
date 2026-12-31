import Rank2.OnlineLocal.Serial
import Rank2.OnlineLocal.SeatRead
import Rank2.Probe.Column

/-! Find a terminal coefficient with a failed local relation.
Mixed-radix enumeration stops at the first failed test. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.LensRun
open Online Local Local.Lens Layout.Seat Large
variable {m q : ℕ}

noncomputable def relation {J : Type} [Fintype J] (u : Line q)
    (x : Line m) (r : Line q) (v : Option (Fin m)) (j : J) : Code (End m q J) Flag :=
  let p := (Code.get .snd x j : Code (End m q J) Scalar)
  let a := (Code.atIdx .fst u : Code (End m q J) Scalar)
  let b := Code.cond (.isZero a) p (.cond (.le (.number 1)
    (.number (v.elim 0 (fun i => i.val+1)))) (.get .snd (v.getD x.1,r.2) j) p)
  Internal.Frag.opposite (.isZero (.sub p (.mul a b)))

@[macro_inline] def relate {J : Type} [Fintype J] [Address J] (u : Line q)
    (x : Line m) (r : Line q) (v : Option (Fin m)) (j : J) :
    EC (relation u x r v j) 128 0 := by emit_ec

def checkFee (q : ℕ) := 4*price q+toll q+256

variable {J : Type} [Fintype J] [Address J]

@[macro_inline] def checkCell (s : Seats m q) (R : Routing q) (u : Assign.Pos s) (j : J) :
    EC (slotValue s.spec R.spec u j) 128 (2*price q+toll q+96) := by
  let x := Assign.origin s u
  let r := R.get u.val
  let y := s.get r.val.1
  let a := relate u.val x.val r.val y.val j
  let b := EC.charge x (Assign.origin_cost s u) (EC.charge r (R.get_cost _)
    (EC.charge y (s.get_cost _) a))
  exact (b.pad (b:=2*price q+toll q+96) (by omega)).relabel (by
    simp only [x,y,r,Assign.origin_val,s.get_val,R.get_val]
    rfl)

def compareCase (s : Seats m q) (R : Routing q) (i : Line q × J) (r : Run (Option (Fin m)))
    (hv : r.val = s.spec.slot i.1.1) (hr : Charge r (price q+20)) :
    EC (compareSlot s.spec R.spec i) (checkFee q) 0 := by
  have hc : 128 ≤ checkFee q := by unfold checkFee;omega
  let h := EC.le (A:=End m q J) (c:=checkFee q)
    (EC.number 1 (by omega))
    (EC.number (r.val.elim 0 (fun a => a.val+1)) (by omega)) (by omega)
  unfold compareSlot
  let a := h.relabel (q:=Code.le (.number 1) (.number (tag (s.spec.slot i.1.1))))
    (by rw [hv];rfl)
  by_cases he : r.val.isSome = true
  · have hu : (s.spec.slot i.1.1).isSome = true := by rw [← hv];exact he
    rw [dite_eq_left hu]
    exact EC.cond (EC.charge r hr a)
      (fun _ => (checkCell s R ⟨i.1,hu⟩ i.2).mono hc le_rfl)
      (fun _ => EC.flag false (by omega)) (by unfold checkFee;omega)
  have hu : ¬ (s.spec.slot i.1.1).isSome = true := by rw [← hv];exact he
  rw [dite_eq_right hu]
  exact EC.cond (EC.charge r hr a) (fun _ => EC.flag false (by omega))
    (fun _ => EC.flag false (by omega)) (by unfold checkFee;omega)

def compareAt (s : Seats m q) (R : Routing q) (i : Line q × J) :
    EC (compareSlot s.spec R.spec i) (checkFee q) 0 :=
  compareCase s R i (s.get i.1.1) (s.get_val _) (s.get_cost _)

def terminalAt (s : Seats m q) (R : Routing q) (p : ℕ) :
    EF (terminal s.spec R.spec (Fin p)) (checkFee q) 3 := by
  let a := OnlineLocal.seek (fun i : Line q × Fin p => compareAt s R i)
    (by unfold checkFee;omega)
  exact a.bind (out:=id) (f:=fun o => Flow.ret (o.map Prod.snd))
    (fun o => EF.ret (o.map Prod.snd))

end Rank2.OnlineLocal.LensRun
