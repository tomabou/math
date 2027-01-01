import FastLDMI.Global.Delivery.Sieve

/-! # Forming the masked interval list in linear time per source -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Delivery
open Finder Finder.Heavy Finder.Inventory Finder.Pressure Shear Pulse
noncomputable section

variable {V W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype W] [DecidableEq W]
    {C D U : Finset V} {i j k : V} {u : W}
    {A B E : Matrix V W K} {q r : V → ℤ} {v : Axis V} {w : Axis W}
    {T : MM.Seed} {β γ M R m n a d e L : ℕ} {b : Bool}
    {x y : V → K} {p : ℤ}
variable {s t : Stage V K} {l r₀ z : Pack V K}
    {P Q : List (Shot V W K)} {S : Finset ℕ} {δ : Heavy.Band V K}

def takeOne (v : Axis V) (C : Finset V) (g : Tag) (s : Shot V W K)
    (l : List (Shear.Term V W K)) := do
  let b ← tagOK s g
  Pulse.test b (fun _ => do
    let y ← Pulse.snd s
    let w ← Pulse.fst s
    let x ← ref w.coeff
    let z ← maskTo v C x
    let a ← Pulse.join y z
    Pulse.cons a l) (fun _ => ref l)

def prepare (v : Axis V) (C : Finset V) (g : Tag) (P : List (Shot V W K)) :=
  roll P ref [] (takeOne v C g)

theorem one_time (v : Axis V) (C : Finset V) (g : Tag) (s : Shot V W K)
    (l : List (Shear.Term V W K)) : (takeOne v C g s l).time ≤ 90+v.len*14 := by
  have a := tag_time s g
  have b := maskTo_time v C s.1.coeff
  simp only [takeOne,bind_time,test_time,Pulse.fst,Pulse.snd,ref_time,
    Pulse.join,Pulse.cons,ref_val]
  split <;> omega

theorem prepare_le (v : Axis V) (C : Finset V) (g : Tag) (P : List (Shot V W K)) :
    (prepare v C g P).time ≤ 3+P.length*(97+v.len*14) := by
  refine le_trans (roll_le (n:=1) (m:=90+v.len*14) (p:=ref) P [] (takeOne v C g)
    (fun _ => le_rfl) (one_time v C g)) ?_
  nlinarith

theorem prepare_val (v : Axis V) (C : Finset V) (g : Tag) (P : List (Shot V W K)) :
    (prepare v C g P).val = (clip P g).map (term C) := by
  induction P with
  | nil => rfl
  | cons s P ih =>
    change (takeOne v C g s (prepare v C g P).val).val = _
    simp only [takeOne,bind_val,test_val,tag_val,maskTo_val,Pulse.snd,Pulse.fst,
      Pulse.join,Pulse.cons,ref_val,ih,clip,List.filter_cons,term]
    split <;> rfl

end
end FastLDMI.Global.Delivery
