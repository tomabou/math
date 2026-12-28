import Tests.RestartPivots

/-!
# The contacts on dates one, three, five and seven

The scan lists and witness arms are finite input certificates. For each
displayed list we enumerate the whole eligible rectangle at the given
date, including the spoke and bridge slots. A separate check verifies
the levels used in the frozen table against the witness arms, pending
entrances and unseen records. These tests leave the choice of scanning
order to the algorithm.
-/

namespace GMP.RestartSweep

open RestartPivots RestartPivots.Slot

abbrev Scan := Nat → List Slot

def roots := [s0,s5,s8,sg,sh,si,sj]

def raw : List Duo :=
  [(A0,A1),(B0,B1),(C0,C1),(D0,D1),(E0,E1),(F0,F1)] ++ direct

def before3 : Scan
  | 0 => roots
  | 1 => [A1,B1,F1,Rg1,Ri1,L1,W1,N1]
  | 2 => [C1,X1,D1,P 1 true,P 2 true,P 3 true,P 4 true,G1,V0]
  | _ => []

def after3 : Scan
  | 2 => before3 2 ++ [C0]
  | 3 => [B0]
  | d => before3 d

def before5 : Scan
  | 3 => after3 3 ++ [Y1,E1,U0]
  | d => after3 d

def frozen : Scan
  | 3 => before5 3 ++ [E0]
  | 4 => [D0]
  | 5 => [xi]
  | d => before5 d

def rebuilt : Scan
  | 0 => [s5,s8,sh,si,sj]
  | 1 => [L1,Rg1,Ri1,N1]
  | 2 => [G1,P 1 true,P 2 true,P 3 true,P 4 true,X1]
  | 3 => [F1,Y1]
  | 4 => [Z0,U1]
  | _ => []

def small (t : Slot) := inner t || t == xi || t == tau

def singletons : Slot → Bool := fun _ => false

/-- Enumerate unordered contacts once, with the higher row first.
Positions of a common merged block or an original pair cannot join. -/
def eligible (k : Table) (group : Slot → Bool) (w : Scan) (date : Nat) : List Duo :=
  ((List.range (date+1)).filter (fun d => d > date/2)).flatMap fun d =>
    (w d).flatMap fun x =>
      ((w (date-d)).filter fun y => k x y && !(group x && group y) &&
        !raw.contains (x,y) && !raw.contains (y,x)).map (x,·)

theorem initial :
    eligible (fundamental path) singletons before3 1 = [] ∧
    eligible (fundamental path) singletons before3 3 = [(C1,B1)] := by decide

theorem nested :
    eligible date3 small after3 3 = [] ∧
    eligible date3 small before5 5 = [(E1,C0)] := by decide

theorem clear : eligible date5 shell frozen 5 = [] := by decide

theorem restart :
    let k := fundamental freshPath
    eligible k singletons rebuilt 1 = [] ∧ eligible k singletons rebuilt 3 = [] ∧
    eligible k singletons rebuilt 5 = [] ∧ eligible k singletons rebuilt 7 = [(Z0,Y1)] :=
  by decide

/-- Compressed alternating arms, written as a source and the pairs
entered in order. The two splices add no original pairs. -/
def arm (t : Slot) : Slot × List Duo :=
  let stem := [(p,q),(xi,tau)]
  let a := stem ++ [(A0,A1)]
  let b := stem ++ [(B0,B1)]
  let c := b ++ [(C1,C0)]
  let d := [(p,q),(F0,F1),(D0,D1)]
  let e := d ++ [(E0,E1)]
  match t with
  | A1 => (s0,a)
  | B1 => (s0,b)
  | F1 => (s0,[(p,q),(F0,F1)])
  | L1 => (s5,[(L0,L1)])
  | W1 => (sg,[(W0,W1)])
  | N1 => (si,[(N0,N1)])
  | Rg1 => (s0,[(Rg0,Rg1)])
  | Ri1 => (s0,[(Ri0,Ri1)])
  | C1 => (s0,a ++ [(C0,C1)])
  | X1 => (s0,a ++ [(X0,X1)])
  | D1 => (s0,d)
  | P j true => (s0,[if j ≤ 2 then (Rg0,Rg1) else (Ri0,Ri1),spoke j])
  | G1 => (s5,[(L0,L1),(G0,G1)])
  | V0 => (sg,[(W0,W1),(V1,V0)])
  | C0 => (s0,c)
  | B0 => (s0,a ++ [(C0,C1),(B1,B0)])
  | Y1 => (s0,a ++ [(X0,X1),(Y0,Y1)])
  | E1 => (s0,e)
  | U0 => (sg,[(W0,W1),(V1,V0),(U1,U0)])
  | E0 => (s0,c ++ [(E1,E0)])
  | D0 => (s0,c ++ [(E1,E0),(D1,D0)])
  | xi => (s0,e ++ [(C0,C1),(B1,B0),(tau,xi)])
  | A0 => (s0,c ++ [(A1,A0)])
  | F0 => (s0,c ++ [(E1,E0),(D1,D0),(F1,F0)])
  | tau => (s0,stem)
  | q => (s0,[(p,q)])
  | x => (x,[])

def aux (e : Duo) := e.1 == p || e.1 == xi || e.1 == tau

def linked (k : Table) (x : Slot) : List Duo → Bool
  | [] => true
  | (a,b) :: rest =>
    let pairs := [(p,q),(xi,tau)] ++ raw
    k x a && (pairs.contains (a,b) || pairs.contains (b,a)) && linked k b rest

def valid (t : Slot) : Bool :=
  let (x,es) := arm t
  let visit := x :: es.flatMap (fun e => [e.1,e.2])
  roots.contains x && visit.getLast? == some t &&
    visit.eraseDups.length == visit.length && linked date5 x es &&
    (es.filter (fun e => !(aux e))).length == level t

def reached := (List.range 6).flatMap frozen ++ [A0,F0,tau,q]

theorem arms : reached.all valid = true := by decide

/-- Every pending entrance has a labelled predecessor and the complementary
price. Each original record outside this partition is central. -/
def pending : List Duo :=
  [(Rg0,s0),(Ri0,s0),(L0,s5),(W0,sg),(N0,si),(X0,A1),
   (P 1 false,Rg1),(P 2 false,Rg1),(P 3 false,Ri1),(P 4 false,Ri1),
   (G0,L1),(V1,W1),(Y0,X1),(U1,V0),(p,s0)]

def unseen : List Slot :=
  (raw.flatMap fun e => [e.1,e.2]).filter fun x =>
    !reached.contains x && !(pending.map Prod.fst).contains x

theorem prices :
    (List.range 6).all (fun i => (frozen i).all (fun x => level x == i)) = true ∧
    pending.all (fun e => reached.contains e.2 && date5 e.1 e.2 &&
      level e.1 + level e.2 == 7) = true ∧
    unseen = [Z0,Z1] ++ (List.range 36).flatMap (fun i => [P (i+5) false,P (i+5) true]) ∧
    unseen.all (fun x => level x == 4) = true := by decide

end GMP.RestartSweep
