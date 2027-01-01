import FastLDMI.Global.Press.Normalize

/-! # Compiling the address and order arrays -/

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

def maskAt (e : Axis U) (D : Layout V U) := mask e fun r => do
  let i ← Pulse.read D.localAt r
  let j ← Pulse.read D.live i
  equal e j r

theorem mask_val (e : Axis U) (D : Layout V U) :
    (maskAt e D).val = D.liveSet := by
  ext r
  simp [maskAt,Pulse.mask_val,Axis.mem_bits,Pulse.read,equal,Layout.liveSet]

theorem mask_le (e : Axis U) (D : Layout V U) :
    (maskAt e D).time ≤ 4+e.len*15 := Pulse.mask_le (n:=11) e (fun _ => le_rfl)

def appendKey (D : Layout V U) (i : V) (l : List U) := do
  let a ← Pulse.read D.archive i
  let u ← Pulse.cons a l
  let b ← Pulse.read D.live i
  Pulse.cons b u

def index (D : Layout V U) (m : Heavy.Machine V K) := do
  let a ← ref m.special
  roll a ref [] (appendKey D)

theorem index_val (D : Layout V U) (m : Heavy.Machine V K) :
    (index D m).val = D.keys m := by
  simp only [index,bind_val,ref_val,roll_val,Layout.keys]
  induction m.special with
  | nil => rfl
  | cons i l ih => rw [List.foldr_cons,List.flatMap_cons,← ih];rfl

theorem index_le (D : Layout V U) (m : Heavy.Machine V K) :
    (index D m).time ≤ 2+(3+m.special.length*26) :=
  Nat.add_le_add_left (roll_le (n:=1) (m:=19) _ _ _ (fun _ => le_rfl) (fun _ _ => le_rfl)) _

def grades (e : Axis U) (D : Layout V U) (q : V → ℤ) := tab e fun r => do
  let i ← Pulse.read D.localAt r
  Pulse.read q i

def priorities (e : Axis U) (D : Layout V U) (s : Slots V) := tab e fun r => do
  let i ← Pulse.read D.localAt r
  let h ← ref s.height
  let y ← Pulse.read h i
  ref (y : ℤ)

def ranking (e : Axis U) (D : Layout V U) (s : Slots V) (q : V → ℤ) := do
  let z ← grades e D q
  let r ← priorities e D s
  let u ← Pulse.join z r
  ref (fun b : Bool => if b then u.2 else u.1)

theorem ranking_val (e : Axis U) (D : Layout V U) (s : Slots V) (q : V → ℤ) :
    (ranking e D s q).val = order D s q := rfl

theorem ranking_le (e : Axis U) (D : Layout V U) (s : Slots V) (q : V → ℤ) :
    (ranking e D s q).time ≤ 16+e.len*26 := by
  have g : (grades e D q).time ≤ 4+e.len*11 := tab_le (n:=7) e (fun _ => le_rfl)
  have h : (priorities e D s).time ≤ 4+e.len*15 := tab_le (n:=11) e (fun _ => le_rfl)
  simp only [ranking,bind_time,Pulse.join,ref_time];omega

end
end FastLDMI.Global.Press
