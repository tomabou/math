import FastLDMI.Tier.Tiny.Offer

/-! # Indexing one local replacement and its charged markers -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Tiny
open Polar Arbor Sectional Trail
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}

variable {δ : ℤ} {w w' : Work V K} {R : Matrix V V K} {l : List V}
    {E : Matrix (V ⊕ V) V K} {g : V → V} {S : Finset V}


open Pulse

def getArea (r : Axis V) (g : V → V) (h : V) := mask r fun i => do
  let j ← Pulse.read g i
  equal r j h

theorem getArea_value (r : Axis V) (g : V → V) (h : V) :
    (getArea r g h).val = area g h := by
  ext; simp [getArea,mask_val,Axis.mem_bits,Pulse.read,equal]

theorem getArea_time (r : Axis V) (g : V → V) (h : V) :
    (getArea r g h).time ≤ 4+r.len*11 :=
  mask_le r (n:=7) (fun _ => le_rfl)

def getPart (r : Axis V) (D C : Finset V) := mask r fun i => do
  let a ← bit D i
  test a (fun _ => bit C i) (fun _ => ref false)

theorem getPart_value (r : Axis V) (D C : Finset V) :
    (getPart r D C).val = D ∩ C := by
  ext; simp [getPart,mask_val,Axis.mem_bits,bit,test_val]

theorem getPart_time (r : Axis V) (D C : Finset V) :
    (getPart r D C).time ≤ 4+r.len*13 := by
  apply mask_le r (n:=9)
  intro i
  simp only [bind_time,test_time,bit,ref_time]; split <;> decide

def touched (r : Axis V) (J C : Finset V) := do
  let a ← countOn r C (fun i => bit J i)
  lt 0 a

theorem touched_value (r : Axis V) (J C : Finset V) :
    (touched r J C).val ↔ (J ∩ C).Nonempty := by
  rw [touched,bind_val,countOn_val]
  have b : C.filter (fun i => (bit J i).val) = J ∩ C := by
    ext; simp [bit,and_comm]
  rw [b]
  simp [Pulse.lt,card_pos]

theorem touched_time (r : Axis V) (J C : Finset V) :
    (touched r J C).time ≤ 7+r.len*23 := by
  rw [touched,bind_time]
  have u := countOn_le r C (f:=fun i => bit J i) (n:=3) (fun _ => le_rfl)
  simp only [Pulse.lt]
  omega

def query (w : Work V K) (i : V ⊕ V) (j : V) :=
  Pulse.view i (fun a => do
    let u ← ref w.links
    Pulse.cell u a j)
    (fun a => do
      let u ← ref w.extra
      Pulse.cell u a j)

theorem query_ok (w : Work V K) (i : V ⊕ V) (j : V) :
    (query w i j).val = inputs w.links w.extra i j ∧ (query w i j).time ≤ 200 := by
  cases i <;> exact ⟨rfl,by change 12 ≤ 200; decide⟩

end
end FastLDMI.Tier.Tiny
