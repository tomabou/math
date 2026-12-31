import NR53.TravelSpec
import NR53.Clusters

/-! Write the new hub, effective price, inter-part contacts and
source. The trial rows are updated separately and never enter the
partition or the clock. -/
set_option autoImplicit false
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs
variable {F U H : Type} [Field F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} 
  {x : Data F} {a : Desk F} {s : State F H (Fin n)} {i j : Fin n}
  {y : Drive F} {z : MapData F} {A : (startHubs R y).Resolution}
  {g : Guide A} {t : ℕ}

def pinAt (x : Data F) (z : MapData F) (i : ℕ) :=
  if wideAt z i then markAt z i else x.2.1 i

def turned (x : Data F) (z : MapData F) (i j : ℕ) :=
  if markAt z i = markAt z j then 0 else bend x z i j

def nextData (x : Data F) (z : MapData F) : Data F :=
  (x.1,tab 0 x.1.1 (pinAt x z),rectangle x.1.2 x.1.1 (turned x z),
    tab 0 x.1.1 (raySource x z))

def newPrice (y : Drive F) (z : MapData F) (t : ℕ) :=
  tab 0 y.1.1.1.1 (fun i => y.1.2 i + (t:ℤ)*rateAt z i)

def along (y : Drive F) (z : MapData F) (t : ℕ) : Drive F :=
  ((nextData y.1.1 z,newPrice y z t),y.2.1-(t:ℤ),y.2.2.1-t,y.2.2.2)

def rowAt (v : Mem F) (z : MapData F) (i : ℕ) :=
  v i - factorAt z i * v (markAt z i)

def carryRows (v : Grid F) (z : MapData F) (n k : ℕ) :=
  rectangle k n (fun i => rowAt (v i) z)

abbrev Packet (F : Type) := Drive F × ℕ × Grid F

def send (x : Packet F) (z : MapData F) (t : ℕ) : Packet F :=
  (along x.1 z t,x.2.1,carryRows x.2.2 z x.1.1.1.1.1 x.2.1)

def go [DecidableEq F] (x : Packet F) : Packet F :=
  if x.1.2.2.1 = 0 then x else send x (travel x.1).1 (travel x.1).2

def plainRow (n : ℕ) (v : Mem F) := fun i : Fin n => v i.val

namespace OnRoot
variable (h : OnRoot R y) (m : Shows z g)
include h m

theorem pin (i : Fin n) :
    (nextData y.1.1 z).2.1 i.val = (g.stage.pin i).val := by
  simp only [nextData,h.data.length,tab_in _ _ i.isLt,pinAt,m.pin,h.data.hub]
  change _ = (g.who i).val
  unfold Guide.who
  by_cases u : wideAt z i.val = true
  · rw [ite_eq_left u,ite_eq_left ((m.full i).mp u)]
  · rw [ite_eq_right u,ite_eq_right (mt (m.full i).mpr u)]; rfl

theorem source_at (i : Fin n) :
    (nextData y.1.1 z).2.2.2 i.val = g.pullRow D.c i := by
  simp only [nextData,h.data.length,tab_in _ _ i.isLt]
  exact m.source h.data.input i

theorem price_at (i : Fin n) :
    newPrice y z t i.val = g.advance (evalAt n y.1.2) t i := by
  simp only [newPrice,h.data.length,tab_in _ _ i.isLt,m.speed]; rfl

theorem turns (i j : Fin n) (b : i.val < y.1.1.1.2) :
    (nextData y.1.1 z).2.2.1 i.val j.val = g.outside D.B i j := by
  simp only [nextData,h.data.length,rectangle_in _ b j.isLt,turned,m.pin,Fin.val_inj,
    m.pulled h.data.mat,Guide.outside,of_apply]
  split_ifs <;> tauto

theorem updated (v : Grid F) (j k : ℕ) (b : j < k) :
    plainRow n (carryRows v z y.1.1.1.1 k j) = g.pullRow (plainRow n (v j)) := by
  ext i
  rw [plainRow,carryRows,h.data.length,rectangle_in _ b i.isLt,Guide.pullRow,m.proj]
  simp [rowAt,m.pin,plainRow]

end OnRoot
end NR53.Front
