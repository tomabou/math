import NR15.Wire.Frame

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP


open NR53 NR15.Run NR15.DP Finset Run.Flow Atlas
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z S W P : Type}
  {R V G H : Finset ℕ} {A : Columns F} {K ρ fee ε : ℝ} {B d n k j i : ℕ}
  {chan : Channel F Z} {z : Z} {z₀ z₁ : Z × Hub F} {r r₀ r₁ : Reply F}
  {sens : Sensor F X} {conf : Source.Params} {m : Msg F} {l : List (Msg F)}
open Line
variable {M : Model R V A} {D : Level M} {J : Zone D X}
  {box : Station D Z Y} {p q : Atlas R V A}
namespace Wire

variable {g : UnitGear F S} {a : UnitGear F X} {b : UnitGear F Y} {v : X → S}
  {e : Meter F X} {sys : Net F S g} {s₀ : X}
  {st : Act X (Msg F)}

open Batch (Mode Kernel Driver Params Marks Page channel params delay waitMax markStep pageStep
  marked filled Plan pageGear)
open Pass (UnitA UnitB Feed Cabinet)
variable {core : Kernel F P} {driver : Driver P} {clk : Mode}
  {slack : 0 < ε} {front : Front.State F X} {table : Back.Index F}


variable {y₀ : Y} {book : Front.Book R V A sens}

theorem Works.sectionRun (h : Works sys (k+8) chan (box.see y₀) r)
    (v : Block sys k sens core driver J front table d slack)
    (e : Limits sys sens driver J d ε fee) (q : 0 < k) (f : front.1 = J.cfg.2.1)
    (book : Front.Book R V A sens) :
    Works sys k (wrap sens core driver J sys.width chan)
      ((layer J sens box).see (build book front table y₀)) r := by
  have first : Works sys (k+6) _ _ r := h.bind v.snd e.toPricing (by omega)
  have stageCD : Works sys (k+4) _ _ r := first.bind v.fst e.toPricing (by omega)
  have stageB : Works sys (k+3) _ _ r := stageCD.prepend (v.backCover e)
  have stageM : Works sys (k+1) _ _ r := stageB.bind v.hot e.toPricing (by omega)
  have full : Works sys k _ _ r := stageM.prepend (v.frontCover e q f)
  intro xs m i j v₁ l t path hr ans
  exact full (v:=v₁) path hr ans

abbrev Address (F X P : Type) :=
  Gear.Choice (Gear.Choice (UnitA F X) (UnitB F X)) (Gear.Choice (Marks (Driver P)) (Page F))

def router (sens : Sensor F X) (core : Kernel F P) (d : ℕ) (slack : 0 < ε) :
    UnitGear F (Address F X P) :=
  Gear.mux (Gear.mux (Front.robot sens).gear (Back.robot sens).gear)
    (Gear.mux (core.gear d slack) (pageGear F))

abbrev Card (F X P : Type) := (Front.State F X × Back.Settings F X × Back.Index F) × Driver P

def card (J : Zone D X) (front : Front.State F X) (table : Back.Index F) (driver : Driver P) :
    Card F X P := ((front,J.cfg,table),driver)

def modeAt (i : ℕ) : Mode := if i < 4 then Batch.warm else if i < 6 then Batch.left else Batch.right

def load (sens : Sensor F X) (x : Card F X P) (i : ℕ) : Address F X P :=
  let c := x.1.2.1
  let p := (modeAt i,c.low,c.amt,c.total)
  let w : Marks (Driver P) := (p,x.2,fun _ => false)
  let y : Page F := (p,fun _ => empty F)
  (decide (i = 0) || decide (i = 3),
    (decide (i = 0),(Front.robot sens).loc x.1.1 [],
      (Back.robot sens).loc (c,x.1.2.2,Pass.pack [],0) []),
    decide (i = 1) || decide (i = 4) || decide (i = 6),w,y)

def inputAt (sens : Sensor F X) (J : Zone D X) (s : Front.State F X)
    (table : Back.Index F) (driver : Driver P) (i : ℕ) : Address F X P :=
  (decide (i = 0) || decide (i = 3),
    (decide (i = 0),(Front.robot sens).loc s [],
      (Back.robot sens).loc (J.cfg,table,Pass.pack [],0) []),
    decide (i = 1) || decide (i = 4) || decide (i = 6),
    marked J driver (modeAt i) ∅,filled J (modeAt i) ∅)

theorem load_eq (sens : Sensor F X) (J : Zone D X) (s : Front.State F X)
    (table : Back.Index F) (driver : Driver P) (i : ℕ) :
    load sens (card J s table driver) i = inputAt sens J s table driver i := by
  have hw : Pass.warmTable J ∅ = fun _ => empty F := by funext k; simp [Pass.warmTable]
  simp [load,inputAt,card,Batch.marked,filled,hw,params,J.low,J.scale]
  funext k;simp [Batch.bits]

end Wire
end NR15.WP
