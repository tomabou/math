import NR15.Wire.Sender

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


abbrev Machine (F X P : Type) :=
  Gear.Choice (Spool F) (Gear.Choice (Source.State F) (Address F X P))

def prog (sens : Sensor F X) (core : Kernel F P) (d : ℕ) (slack : 0 < ε) :
    UnitGear F (Machine F X P) :=
  Gear.mux (sender F) (Gear.mux (Source.gear F) (router sens core d slack))

abbrev Pack (F X P : Type) := (ℕ × Mem (Card F X P)) × Mem (Msg F) × Source.Params × Reply F
def layers (u : Pack F X P) := u.1.1
def length (u : Pack F X P) := 8*layers u + 2
def bottom (u : Pack F X P) := 8*layers u + 1
def line (u : Pack F X P) (j : ℕ) := 8*(layers u - j)+1

def cellAt (sens : Sensor F X) (u : Pack F X P) (i : ℕ) : Machine F X P :=
  let c := u.1.2 (layers u-1-(i-1)/8)
  (decide (i = 0),(0,u.2.1),decide (i = bottom u),(u.2.2.1,false,u.2.2.2),
    load sens c ((i-1)%8))

def net (sens : Sensor F X) (core : Kernel F P) (d : ℕ) (slack : 0 < ε)
    (u : Pack F X P) (B : ℕ) (K ρ : ℝ) : Net F (Machine F X P) (prog sens core d slack) where
  size := length u
  width := B
  price := K
  drift := ρ
  start := tab (cellAt sens u 0) (length u) (cellAt sens u)

theorem fixed_cellAt (sens : Sensor F X) :
    Fixed F (fun a : Pack F X P × ℕ => cellAt sens a.1 a.2) := by
  have t := Fixed.var (F:=F) (X:=Pack F X P × ℕ)
  have h : Fixed F (fun a : Pack F X P × ℕ =>
      (a.1.1.2 (layers a.1-1-(a.2-1)/8),(a.2-1)%8)) := by circuit
  have u := h.seq (fixed_load sens)
  exact (t.pair u).seq (show Fixed F (fun a : (Pack F X P × ℕ) × Address F X P =>
    (decide (a.1.2 = 0),((0:ℕ),a.1.1.2.1),decide (a.1.2 = bottom a.1.1),
      (a.1.1.2.2.1,false,a.1.1.2.2.2),a.2)) by circuit)

variable {u : Pack F X P}
local notation "sys₀" => net sens core d slack u B K ρ

theorem first : Socket sys₀ 0 (sender F) (0,u.2.1) := by
  have e : Socket sys₀ 0 (prog sens core d slack) (cellAt sens u 0) := by
    exact ⟨_,Gear.Plug.id,(tab_in (cellAt sens u 0) (cellAt sens u) (show 0 < length u by unfold length;omega)).symm⟩
  simp only [prog,cellAt] at e
  exact e.left

theorem last : Socket sys₀ (bottom u) (Source.gear F) (u.2.2.1,false,u.2.2.2) := by
  have e : Socket sys₀ (bottom u) (prog sens core d slack) (cellAt sens u (bottom u)) :=
    ⟨_,Gear.Plug.id,(tab_in (cellAt sens u 0) (cellAt sens u) (show bottom u < length u by unfold bottom length;omega)).symm⟩
  have q : bottom u ≠ 0 := by unfold bottom;omega
  simp only [prog,cellAt,decide_eq_false q,decide_true] at e
  exact e.right.left

theorem sectionAt (v : j < layers u) :
    Routed sys₀ (line u (j+1)) sens core (u.1.2 j) d slack := by
  intro i h
  let k := line u (j+1)+i
  have a : k < bottom u := by unfold k line bottom;omega
  have b : k ≠ 0 := by unfold k line;omega
  have e : Socket sys₀ k (prog sens core d slack) (cellAt sens u k) :=
    ⟨_,Gear.Plug.id,(tab_in (cellAt sens u 0) (cellAt sens u) (show k < length u by unfold bottom at a;unfold length;omega)).symm⟩
  have p : layers u-1-(k-1)/8 = j := by unfold k line;omega
  have q : (k-1)%8 = i := by unfold k line;omega
  simp only [prog,cellAt,decide_eq_false b,decide_eq_false a.ne,p,q] at e
  exact e.right.right

end Wire
end NR15.WP
