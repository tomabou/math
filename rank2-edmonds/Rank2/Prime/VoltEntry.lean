import Rank2.Prime.VoltMask

/-! Materialize normalized Naji labels on the exact portion of the graph. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

open Rank2.Internal.Cut (AddrV SelectV Track Mask PrimeReply)
open Rank2.Internal.Star (TableW)
open Frag
variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {m d h w n l N L : ℕ}
    {A B D : Wire} {x : A K} {y : B K} {W Z : Cells m K}
    {z : Fin d → K} {s : Support m} {o i j k : Fin m}
variable {T : Tariff m} {U V : Prop} {p q : Code A (PrimeReply m)} {r : PrimeReply m K}
variable {E : Supply d m} {need : Bool}
open Atomic
namespace Scan
open Numeric
variable {a b t : K} {u v : Fin m}
variable {p q τ σ : Fin m → Fin m}
variable {μ : Fin m → ℕ}
namespace Voltage
open Two
variable {f r : Fin m → K} {c : K}
variable {S : Set (Fin m)}
open scoped Classical


def data (z : Fin d → K) (W : Cells m K) (p q σ τ : Fin m → Fin m) (f : Fin m → K)
    (S : Set (Fin m)) : Prefix d m K :=
  (((((z,W),p,q),σ,τ),f),Cut.included S)

def labelF (d : ℕ) (i j : Fin m) : Code (Prefix d m) Scalar :=
  .cond (keptF d i j)
    (.add (slotF (localW d m) (localP d m) (.addr i) (.addr j))
      (.cond (adjacent d i j) (.atIdx (localF d m) i) (.lit false))) (.lit false)

def gapF (d : ℕ) (i j : Fin m) : Code (Prefix d m) Scalar :=
  .cond (both (ne (.addr i) (.addr j)) (opposite (inducedF d i j))) (.lit true) (.lit false)

def entry (d : ℕ) (i j : Fin m) : Fin 2 → Fin 2 → Code (Prefix d m) Scalar :=
  fun a b => if a = 0 then if b = 0 then labelF d i j else .lit false
    else if b = 0 then .cond (inducedF d i j) (.lit true) (.lit false)
    else .add (labelF d j i) (gapF d i j)

variable (z W p q σ τ f S) (i j : Fin m)

theorem induced_ok :
    val (inducedF d i j) (data z W p q σ τ f S) = true ↔ Induced W S i j := by
  rw [inducedF,val_both,adjacent,edge_iff,data,kept_ok]
  exact and_assoc

theorem label_ok :
    val (labelF d i j) (data z W p q σ τ f S) = label W (radii W p) f S i j := by
  rw [labelF,val_cond]
  unfold Two.label
  apply if_congr
  · exact kept_ok ..
  · rw [val_add,slotF_eq,val_cond]
    apply congrArg (slot W (radii W p) i j + ·)
    apply if_congr
    · exact edge_iff ..
    · rfl
    · rfl
  rfl

theorem gap_ok :
    val (gapF d i j) (data z W p q σ τ f S) =
      if i ≠ j ∧ ¬Induced W S i j then (1:K) else 0 := by
  rw [gapF,val_cond]
  apply if_congr
  · rw [val_both,ne_iff,val_addr,val_addr,val_opposite,induced_ok]
  · rfl
  rfl

theorem entry_ok (a b : Fin 2) :
    val (entry d i j a b) (data z W p q σ τ f S) =
      units W (radii W p) f S i j a b := by
  fin_cases a <;> fin_cases b
  · exact label_ok ..
  · exact val_false _
  · change val (Code.cond (inducedF d i j) (.lit true) (.lit false)) _ = _
    rw [val_cond]
    exact if_congr (induced_ok ..) rfl rfl
  change val (Code.add (labelF d j i) (gapF d i j)) _ = _
  rw [val_add,label_ok,gap_ok]; rfl

theorem entry_cap (d : ℕ) (i j : Fin m) (a b : Fin 2) : cap (entry d i j a b) ≤ 4096 := by
  unfold entry
  split <;> split <;>
    simp only [labelF,gapF,inducedF,adjacent,Atomic.edge,ne,opposite,Bridge.Scene.same,
      keptF,both,localW,localP,localF,slotF,radiusF,level,col,world,rowT,row,nonT,non,getGap,Code.divide,getP,getH,getR,box,Code.get,Code.atIdx,Code.add,Code.sub,cap] <;>
    decide

end Voltage

end Scan

end Rank2.Prime
