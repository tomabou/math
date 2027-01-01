import FastLDMI.Global.Press.Layout

/-! # Issuing the forward and rollback cores from a single local machine -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Press
open Finder Finder.Heavy Finder.Shadow Pulse Delivery
noncomputable section

variable {V U K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [DecidableEq K]
    {v : Axis V} {e : Axis U} {s : Slots V} {B : Matrix V V K}
    {m : Heavy.Machine V K} {u : Record V K} {q : V → ℤ} {a l : ℤ}
    {η f g : V → K} {k h p i j : V} {r : U} {γ n L : ℕ} {S : Finset ℕ}
    {δ : Bool} {x y : U → K} {w : Heavy.Band V K} {src : (V → K) → ℕ → K}
variable {D : Layout V U} (d : Placed D m) (o : Heavy.Core k p s f h u m src γ)
    (c : Heavy.Issued k s B f h q a u m γ)

abbrev Pairing (U K : Type) := (U × K) × (U × K)

def pairAt (D : Layout V U) (η : V → K) (δ : Bool) (x : U → K)
    (y : V → K) (r : K) (i : V) := do
  let a ← Pulse.read D.live i
  let b ← Pulse.read D.archive i
  let α ← Pulse.read η i
  let z ← Pulse.read y i
  let t ← fmul α r
  let z' ← fsub z t
  let u ← test δ (fun _ => Pulse.read x b) (fun _ => ref z')
  let v ← test δ (fun _ => ref 0) (fun _ => Pulse.read x a)
  let f ← Pulse.join a u
  let g ← Pulse.join b v
  Pulse.join f g

def records (D : Layout V U) (η : V → K) (δ : Bool) (x : U → K)
    (y : V → K) (r : K) (l : List V) :=
  roll l (pairAt D η δ x y r) [] Pulse.cons

def write (p : U × K) (x : U → K) := do
  let i ← Pulse.fst p
  let r ← Pulse.snd p
  put x i r

def update (p : Pairing U K) (x : U → K) := do
  let a ← Pulse.fst p
  let b ← Pulse.snd p
  let y ← write b x
  write a y

def keep (D : Layout V U) (η : V → K) (δ : Bool) (x : U → K)
    (y : V → K) (r : K) (l : List V) := do
  let u ← records D η δ x y r l
  roll u ref x update

def focus (D : Layout V U) (δ : Bool) : V → U :=
  if δ then D.archive else D.live

/-- An offset of one leaves index zero for the new normalization
source. The data retained for a row consist of a scalar and the
previous pointer. Indexing uses the tag and a single subtraction. -/
def shifted (r : K) (q : ℕ → K) : ℕ → K
  | 0 => r
  | n+1 => q n

/-- A gathered input is a view through a stored address array, with
constant access per scalar. All assignments are staged before overwriting
the input. -/
def core (D : Layout V U) (k : V) (m : Heavy.Machine V K)
    (η : V → K) (δ : Bool) (x : U → K) := do
  let p ← test δ (fun _ => ref D.archive) (fun _ => ref D.live)
  let z ← ref (x ∘ p)
  let circuit ← ref m.up
  let out ← circuit z
  let y ← Pulse.fst out
  let q ← Pulse.snd out
  let r ← Pulse.read y k
  let l ← ref m.special
  let X ← keep D η δ x y r l
  let b ← Pulse.join r q
  Pulse.join X (shifted b.1 b.2)

def readout (D : Layout V U) (m : Heavy.Machine V K) (δ : Bool) (x : U → K) :=
  (m.up (x ∘ focus D δ)).val

def vectorAt (D : Layout V U) (k : V) (m : Heavy.Machine V K)
    (η : V → K) (δ : Bool) (x : U → K) :=
  let z := readout D m δ x
  (keep D η δ x z.1 (z.1 k) m.special).val

theorem core_val (D : Layout V U) (k : V) (m : Heavy.Machine V K)
    (η : V → K) (δ : Bool) (x : U → K) :
    (core D k m η δ x).val =
      (vectorAt D k m η δ x,shifted ((readout D m δ x).1 k) (readout D m δ x).2) := by
  cases δ <;> rfl

end
end FastLDMI.Global.Press
