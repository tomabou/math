import NR15.Expense.Pay
import NR15.Survive.Failed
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
  {sys : Net F S g} {s₀ : X}
  {st : Act X (Msg F)}

open Batch (Mode Kernel Driver Params Marks Page channel params delay waitMax markStep pageStep
  marked filled Plan pageGear)
open Pass (UnitA UnitB Feed Cabinet)
variable {core : Kernel F P} {driver : Driver P} {clk : Mode}
  {slack : 0 < ε} {front : Front.State F X} {table : Back.Index F}

variable {marks tips : Mem ℕ} {T : Caps} {u : Pack F X P}
open WP.Front (Book Fit Sync minId)
variable {w : Stock M marks tips} {e : Installed J sens tips}
variable {y : Y}
open Pass (entitled reserveHot loadCost score privateFee)
variable {span cost₀ cost₁ : Widths}
variable {C : Columns F} {vecs : Mem (Vector F)} {o : Atlas R V A} {ledger : Log F}
local notation "sys₀" => net sens core d slack u B K ρ
variable {t : Test} {xs ys : Schedule} {root : ℕ} {ys₀ : Y} {f : Caps → ℕ}
variable {opt : Option Test} {rep : ℕ → ℕ} {β : Bool}
variable {steps : ℕ → Level M} {cost : ℕ → Widths}

namespace Expense
open Root.Bands (count)
variable {N L M₀ Q w r₀' k₀ t₀ : ℕ} {τ : ℝ}


abbrev Input (F X Y P : Type) := Args F X P × (ℕ × ℕ) × Mem Bool × Y
abbrev Output := ℕ × Mem ℕ × Mem Bool

variable {full : Sensor F Y} {x : Y} {mask : Mem Bool}
def readIn (i : Input F X Y P) (r : Reply F) : ReplyIn F Y :=
  (i.2.1,i.2.2.1,i.2.2.2,r)
def fetch (sens : Sensor F X) (core : Kernel F P) (d : ℕ) (slack : 0 < ε)
    (full : Sensor F Y) : Row (Input F X Y P) Output :=
  fun i o k => ∃ r c, executes sens core d slack i.1 r c ∧ c ≤ k ∧
    (charge full (readIn i r):ℝ) ≤ k ∧ report full (readIn i r) = o

theorem bill_fetch (sens : Sensor F X) (core : Kernel F P) (d : ℕ) (slack : 0 < ε)
    (full : Sensor F Y) : Bill F (fetch sens core d slack full) := by
  apply Bill.uniform
  intro I a b T h
  choose r c w z l y using h
  have p := ((paid sens core d slack).paid (a:=fun i => (a i).1) (b:=r) (T:=c) w).mono z
  have bud : Budget T := fun i => (w i).1.trans (z i)
  have a₀ := Fixed.var.paid (F:=F) a bud
  have g := a₀.snd.fst.pair (a₀.snd.snd.fst.pair (a₀.snd.snd.snd.pair (a₀.fst.seq p)))
  exact (g.seq ((quick_report full).app (a:=fun i => readIn (a i) (r i)) bud l)).congr y

def fuel (N : ℕ) := 10000000*N*N
def start (N w : ℕ) (u : Pack F X P) (k : ℕ × ℕ) (mask : Mem Bool) (x : Y) :
    Input F X Y P := ((u,batch N w,fuel N),k,mask,x)

def chargeAll (N Q w L : ℕ) (τ : ℝ) (T : Caps) (k : ℕ) :=
  bound N Q w L τ T + (N:ℝ)*k

namespace Frame
variable (s : Frame N Q w L τ)
include s

theorem minCost (T : Caps) : (N:ℝ) ≤ mass N Q w L T * τ :=
  (Nat.cast_le.mpr (s.low.trans (Nat.le_add_right _ _))).trans
    (le_mul_of_one_le_right (by positivity) s.one)

theorem maxFuel (h : Stat N Q L M (layers u) xs.length (cost (layers u))) :
    limitFuel M u xs (spanAt N Q) cost ≤ fuel N := by
  have c : base N 1 L ≤ 16*N*N := by
    rw [base,batch,Nat.mul_one,Nat.mul_assoc]
    have e := h.sq.trans (Nat.mul_le_mul_left 16 s.big)
    exact (Nat.mul_le_mul_left N e).trans_eq (by ring)
  have f := (show Frame N Q 1 L τ from ⟨s.scale,s.small,s.big,by decide,s.one⟩).quote_bound h
    (fun _ => range M.tickets)
  have a : M.tickets*Q ≤ N*N := Nat.mul_le_mul h.bound s.big
  have b := Nat.mul_le_mul_right N h.bound
  have t := Nat.mul_pos s.wide s.wide
  simp only [mass,volume,card_range,spanAt,ite_false,ite_true,Bool.false_eq_true] at f
  unfold limitFuel capacity fuel
  rw [Nat.mul_assoc 16] at c
  rw [Nat.mul_assoc 10000000]
  omega

end Frame
end Expense
end Wire
end NR15.WP
