import FastLDMI.Small.Code.Slab

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Small.Code
open Arbor Polar Motion Isle Pulse
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {u : ℤ} {m : V → V}
variable {W : Type} [Fintype W] [DecidableEq W] {B A n r fee : ℕ} {D : Finset V}
variable {S : V → Answer V K} {Z : V → Matrix V V K}


variable {o : V → V → Pulse K} {F : V → Pulse K} {l₀ : List V}

theorem square_time (v : Axis V) (C : Finset V) (z : ∀ i ∈ C, ∀ j ∈ C, (o i j).time ≤ n) :
    (slab v v C C o).time ≤ (200+n)*extent v C := by
  have t := sum_le_sum (s:=C) fun i d => sum_le_sum (s:=C) fun j t => z i d j t
  simp only [sum_const,smul_eq_mul] at t
  have g := slab_le v v C C o
  rw [extent]
  apply g.trans
  rw [← sq,Nat.add_mul]
  have b : C.card*(C.card*n) ≤ n*(v.len+1+C.card^2) := by
    rw [← Nat.mul_assoc,← sq,mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_add_left ..)
  omega

theorem square_val (v : Axis V) (C : Finset V)
    (z : ∀ i ∈ C, ∀ j ∈ C, (o i j).val = L i j) :
    (slab v v C C o).val = cut C L := by
  ext i j
  rw [slab_val,cut,of_apply]
  split
  · rename_i d; exact z i d.1 j d.2
  rfl

def fieldSum (l : List V) (F : V → Pulse K) := roll l F 0 fadd

theorem sum_val (l : List V) (d : l.Nodup) (F : V → Pulse K) :
    (fieldSum l F).val = ∑ i ∈ l.toFinset, (F i).val := by
  rw [fieldSum,roll_val,List.sum_toFinset _ d]
  clear d
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.foldr_cons,List.map_cons,List.sum_cons,ih]; rfl

theorem sum_le (l : List V) (a : ∀ i, (F i).time ≤ n) :
    (fieldSum l F).time ≤ 3 + l.length*(n+9) :=
  roll_le (m:=3) l 0 fadd a (fun _ _ => le_rfl)

def listing (v : Axis V) (C : Finset V) := (collect v C).val

theorem toFin (v : Axis V) (C : Finset V) : (listing v C).toFinset = C := by
  ext; simp [listing,collect_val,v.contains]

theorem uniq (v : Axis V) (C : Finset V) : (listing v C).Nodup := by
  rw [listing,collect_val]
  exact v.nodup.filter _

theorem len (v : Axis V) (C : Finset V) : (listing v C).length = C.card := by
  simpa only [toFin] using (List.toFinset_card_of_nodup (uniq v C)).symm

theorem listed (v : Axis V) (C : Finset V) (F : V → Pulse K) :
    (fieldSum (listing v C) F).val = ∑ i ∈ C, (F i).val := by
  rw [sum_val _ (uniq ..),toFin]


end
end FastLDMI.Small.Code
