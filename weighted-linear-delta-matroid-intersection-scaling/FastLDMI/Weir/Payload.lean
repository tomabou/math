import FastLDMI.Weir.Correct
import FastLDMI.Crag.Rank

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Weir
open Global.Finder Arms Polar Gale Coast Shoal Crag Reef Ford
noncomputable section

variable {U V K : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Field K]
    {i j : U} {x y : U → K} {g f : V → K} {v : V} {s t d a : Finset V}
    {A X Y : Site V K} {c N b n b' n' : ℕ} {z : Bool} {p : V}
    {C : Context U V K} {L M : Ledger U V K} {P Z R : List (Ink U V K)}
    {e u : Ink U V K} {T W : Folio U V K}
    {J : List U} {r : Record U K}

variable {w : Bridge C s f A t z} {j₀ : Tail C f A t a}
    {h : Correct C A L} {k : Correct C (full t f p) M}


def plus {E : Type} (P Q : List E) := Pulse.roll P Pulse.ref Q Pulse.cons

theorem plus_ok {E : Type} (P Q : List E) :
    (plus P Q).Ensures (· = P ++ Q) (3+P.length*12) := by
  refine ⟨?_,Pulse.roll_le _ _ _ (n:=1) (m:=5) (fun _ => le_rfl) (fun _ _ => le_rfl)⟩
  rw [plus,Pulse.roll_val]
  induction P <;> simp [Pulse.cons, *]

def quick (z : Bool) (T W : Folio U V K) (g : V → K) := do
  let t ← Pulse.ref T.fast
  let w ← Pulse.ref W.fast
  let x ← t g
  let y ← w g
  let v ← Pulse.fst x
  let u ← Pulse.fst y
  let a ← plus v u
  let b ← Pulse.test z (fun _ => Pulse.snd x) (fun _ => Pulse.snd y)
  Pulse.join a b

def combine (d : Axis V) (x : Pull V) (y : Option (Pull V)) : Pull V := fun _ => do
  let u ← x ()
  Pulse.cases y (fun _ => Pulse.ref u) fun p => do
    let v ← p ()
    Cove.merge d u v

def one (d : Axis V) (a : Option (Pull V)) (x : Stub U V) := do
  let i ← Pulse.fst x
  let y ← Pulse.snd x
  let g ← Pulse.ref (combine d y a)
  Pulse.join i g

def items (d : Axis V) (a : Option (Pull V)) (T W : Folio U V K) := do
  let x ← Pulse.ref T.items
  let y ← Pulse.ref W.items
  Pulse.roll x (one d a) y Pulse.cons

def raw (d : Axis V) (a : Option (Pull V)) (T W : Folio U V K) (g : V → K) := do
  let u ← Pulse.ref T.raw
  let v ← u g
  Pulse.cases v (fun _ => do
    let y ← Pulse.ref W.raw
    y g) fun f => do
      let j ← Pulse.ref (combine d f a)
      Pulse.ref (some j)

def make (d : Axis V) (z : Bool) (Y : Option (Pull V)) (T W : Folio U V K) := do
  let l ← items d Y T W
  let r ← Pulse.test z (fun _ => Pulse.ref T.rods) (fun _ => Pulse.ref W.rods)
  Lagoon.pack l r (quick z T W) (raw d Y T W)

def join (d : Axis V) (z : Bool) (B : Matrix V V K) (A : Site V K)
    (T W : Folio U V K) := do
  let p ← Pulse.ref A.pivot
  let g ← Pulse.read B p
  let v ← Pulse.ref W.raw
  let y ← v g
  make d z y T W


end
end FastLDMI.Weir
