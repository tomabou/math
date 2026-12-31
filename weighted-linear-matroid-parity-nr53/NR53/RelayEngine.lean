import NR53.AlarmLive
import NR53.AlarmLaunch
import NR53.AlarmActivateCost

/-! Extract one finite contact scanner, fixed before any client, dimensions or sequence of moves. Its cost and postcondition apply for every valid simultaneous interpretation of the same machine state. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm.Relay
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j h r s t w c l d : ℕ}
variable {u : Plan} {z : Banks} {P : Clocks} {K : Keys} {Q V : Axis}
  {a : Front.Drive F} {v : Held.Frame F} {g : Routing}

abbrev Gadget (F : Type) := Plan × Routing × Held.Frame F
abbrev Scan (F : Type) [Field F] [DecidableEq F] :=
  Code F (Gadget F × Banks × ℕ) Jump

def Ready (u : Plan) (a : Front.Drive F) (g : Routing) (v : Held.Frame F) (w : ℕ) :=
  Held.Stored v w ∧ WithinBoard u g v.1.2 ∧ Agrees u a (routed g (Held.now v))

def Performs (p : Scan F) (C : ℕ) :=
  ∀ u a P K z t g v w (B : ℝ), Prepared u a P K z t → Ready u a g v w →
    Fits u B → (w:ℝ) ≤ B →
    let y := p.run ((u,g,v),z,deadline a)
    ∃ k, Moved u a P K t y.1 k ∧ (y.2:ℝ) ≤ C * scanCost k B

structure Case (F : Type) [Field F] [DecidableEq F] where
  port : Gadget F
  banks : Banks
  num : Front.Drive F
  prices : Clocks
  keys : Keys
  time : ℕ
  cap : ℕ
  tariff : ℝ
  prep : Prepared port.1 num prices keys banks time
  data : Ready port.1 num port.2.1 port.2.2 cap
  fits : Fits port.1 tariff
  room : (cap:ℝ) ≤ tariff

theorem engine (F : Type) [Field F] [DecidableEq F] :
    ∃ p : Scan F, ∃ C, Performs p C := by
  let e := Fixed.var (F:=F) (X:=Gadget F)
  obtain ⟨r,k,h,p,C,j⟩ := Alarm.live
    (x:=Case.port (F:=F)) (t:=Case.time) (a:=Case.num) (P:=Case.prices)
    (K:=Case.keys) (z:=Case.banks) (k₁:=Case.cap) (T:=Case.tariff)
    e.fst e.snd.fst e.snd.snd Case.fits Case.prep (fun i => i.data.1)
    Case.room (fun i => i.data.2.1) (fun i => i.data.2.2)
  refine ⟨p,C,?_⟩
  intro u a P K z t g v w B d s b l
  let i : Case F := ⟨(u,g,v),z,a,P,K,t,w,B,d,s,b,l⟩
  have y : (p.run ((u,g,v),z,deadline a)).1 = r i := (j i).1
  exact ⟨k i,by rw [y];exact h i,(j i).2⟩

end NR53.Alarm.Relay
