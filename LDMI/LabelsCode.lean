import LDMI.InputCode

/-! The pair involution, transient copy involution and assigned
costs. All three are arrays built by inspecting scalar index tags. -/
namespace LDMI.Compile
open Prog Reduction
variable {K W E X Y B Γ : Type} [Field K] [DecidableEq K] [Field W] [LinearOrder W]
  {m : Scale K W}
set_option synthInstance.maxSize 1200

def partners (m : Scale K W) (E X Y : Type) : Prog m 0 400
    (fun i : Main E X Y => Reduction.partner i) := by
  let D := Dummies X Y
  let L := Side E X
  let R := Side E Y
  let e := arg m E
  let x := arg m X
  let y := arg m Y
  let lPub := (((e.left Y).left E).right L).left D
  let rPub := (((e.left X).left E).left R).left D
  let lPriv := ((x.left Y).left (Fin 1)).right (L ⊕ R)
  let rPriv := ((y.right X).left (Fin 1)).right (L ⊕ R)
  let lTag := ((e.right (E ⊕ X)).left R).left D
  let rTag := ((e.right (E ⊕ Y)).right L).left D
  let l := (lPub.either lPriv).either lTag
  let r := (rPub.either rPriv).either rTag
  let dx := (((x.right E).left E).left R).left D
  let dy := (((y.right E).left E).right L).left D
  let extra := ((arg m (Fin 1)).right (X ⊕ Y)).right (L ⊕ R)
  let dummy := (dx.either dy).either extra
  refine (((l.either r).either dummy).fit _ _).congr ?_
  rintro ((((_|_)|_)|((_|_)|_))|((_|_)|_)) <;> rfl

variable (v : Grid m E X Y B)

def mates (Γ : Type) : Prog m 1 510
    (fun _ : Γ => (mate : Arena E X Y B → Arena E X Y B)) := by
  let arm := (partners m E X Y).mapSum (Prog.swap m (B ⊕ B) (B ⊕ B))
  exact (((Prog.last m Γ (Arena E X Y B)).seq arm).tab v.all).fit _ _

def duplicates (Γ : Type) : Prog m 1 180
    (fun _ : Γ => (reflect : Arena E X Y B → Arena E X Y B)) := by
  let flip := Prog.swap m B B
  let t := (arg m (Main E X Y)).mapSum (flip.mapSum flip)
  exact (((Prog.last m Γ (Arena E X Y B)).seq t).tab v.all).fit _ _

def publicId (m : Scale K W) (E X Y B : Type) :
    Prog m 0 180
      (fun x : Arena E X Y B => match x with
        | .inl (.inl (.inl (.inl (.inl e)))) => some e
        | .inl (.inl (.inr (.inl (.inl e)))) => some e
        | _ => none) := by
  let left := ((arg m E).yes.either (no m X E)).either (no m E E)
  let right := ((arg m E).yes.either (no m Y E)).either (no m E E)
  let main := (left.either right).either (no m (Dummies X Y) E)
  refine ((main.either (no m ((B ⊕ B) ⊕ (B ⊕ B)) E)).fit _ _).congr ?_
  rintro (((((_|_)|_)|((_|_)|_))|_)|_) <;> rfl

def prices : Prog m 1 550
    (fun I : Input E X Y K W => (endpoint I : Arena E X Y B → W)) := by
  let Γ := Input E X Y K W × Arena E X Y B
  let e := arg m (Γ × E)
  let price := e.fst.fst.weight.get v.pub e.snd
  let cost := ((nil m _).ltW price).ite price price.opp
  let x := (arg m Γ).snd.seq (publicId m E X Y B)
  let cell := x.casesOpt (nil m Γ) cost
  refine ((cell.tab v.all).fit _ _).congr fun I => ?_
  funext i
  rcases i with (((((_|_)|_)|((_|_)|_))|_)|_) <;> rfl

variable [DecidableEq E] [LinearOrder X] [LinearOrder Y] [DecidableEq B]
  [Fintype E] [Fintype X] [Fintype Y] [Fintype B]

def frame : Prog m 1 6600
    (fun I : Input E X Y K W => (supply B I).f) := by
  let Γ := Input E X Y K W
  exact (mkFrame (mates v Γ) (actual v Γ) (compulsory v) (slotsMask v Γ)).fit _ _

end LDMI.Compile
