import FastLDMI.Window.Stride.Meter

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Conform
noncomputable section
namespace Stride
open MM Queue Session Arms.Dag Foil Spool
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {C H J : Finset V} {m g : V → V} {q : V → ℤ}
  {l : ℤ} {f : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N' L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e N : ℕ}
  {d : MM.Bank} {ε α : ℝ} {c u : Bool} {R T : V → Prop}
  {a p : Slot V K} {s s' : Live V K}
structure Board (V K : Type) where
  info : Foil.Plate V K
  stream : Twin V K

def Board.low (s : Board V K) : Store V K := s.info.atB s.stream.main

def Board.high (s : Board V K) : Store V K := s.info.mask s.stream.main

structure Slip (V : Type) where
  zone : Finset V
  root : V
  len : ℤ
  key : V

structure Press (V K : Type) where
  note : Slip V
  info : Foil.Plate V K
  shear : Slot V K
  light : Finset V
  plus : Matrix V V K

def prepare (v : Axis V) (p : Foil.Plate V K) (h r : V) (l : ℤ) (f : V → K)
    (o : Store V K) :=
  let c := Spool.group v p.m h
  let u := Crown.groups v o.m c.value h
  let w := Spool.clip v c.value f
  let a := Spool.shear v false c.value h w.value
  let y := Spool.cut v p c.value o
  let z := pack v c.value u.value.2 (readCut c.value o.B)
  (⟨⟨⟨c.value,h,l,r⟩,y.value,a.value,u.value.2,z.value⟩,
    c.cost+u.cost+w.cost+a.cost+y.cost+z.cost+steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.write,.write,.write,.write,.write,.write,
      .write,.write,.write,.write,.write,.write,.write,.write]⟩ :
      Result (Press V K))

def pressed (x o : Store V K) (h r : V) (l : ℤ) (f : V → K) (C H : Finset V) :
    Press V K :=
  ⟨⟨C,h,l,r⟩,splitAt (plate x) C o,Foil.slot false C h (strip C f),C \ H,inside C o.B⟩

theorem prepare_ok (v : Axis V) (u : Gate P Y C h l f x o) (r : V) :
    let y := prepare v (plate x) h r l f o
    ∃ H, Crown.Major C o.m H ∧ y.value = pressed x o h r l f C H ∧
      y.cost ≤ 700*(v.len+1+C.card*(C \ H).card) := by
  obtain ⟨a,p⟩ := Spool.group_ok v u.label
  obtain ⟨m,c,s⟩ := Crown.groups_ok v o.m u.left
  obtain ⟨q,t⟩ := Spool.clip_ok v C f
  obtain ⟨b,j⟩ := Spool.shear_ok v false C h (strip C f)
  obtain ⟨e,g⟩ := Spool.cut_ok v (plate x) C o
  obtain ⟨_,_,-,n⟩ := u.low
  obtain ⟨d,k⟩ := pack_cut v (B:=o.B) (Foil.frame n m)
  have a' : (Spool.group v (plate x).m h).value = C := a
  have p' : (Spool.group v (plate x).m h).cost ≤ 7+v.len*11 := p
  simp only [prepare,a',c,q,b,e,d,steps,List.length_nil,List.length_cons]
  refine ⟨_,m,rfl,?_⟩
  omega

end Stride

end
end FastLDMI.Gliding
