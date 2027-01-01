import FastLDMI.Heron.Blocks

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Heron
open Global.Finder Arms Polar Star Crane Pulse
noncomputable section
variable {U K : Type} [Fintype U] [DecidableEq U] [Field K]
    {S : Slots U} {h i j k p : U} {B : Matrix U U K} {f g x : U → K} {q : U → ℤ} {a : ℤ}
    {w : Heavy.Problem S B f h q a} {d e : Finset U} {l : List U}
variable {r : Fin l.length → U} {t : Plan S h l r} {y z : Fin l.length} {u v : Finset (V l)}
variable {M : List (V l)} {c : Crown S h l M} {b : V l}
attribute [local instance 2000] instBEqOfDecidableEq
variable {R : List (V l)} {D : Axis (V l)} {w₀ : Axis U} {n : ℕ}


def length {X : Type} (L : List X) := roll L (fun _ => ref 1) 0 plus

theorem length_val {X : Type} (L : List X) : (length L).val = L.length := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    unfold length at *
    rw [roll]
    simp only [plus,ref_val,ih,List.length_cons]
    omega

theorem length_time {X : Type} (L : List X) : (length L).time ≤ 3+L.length*10 :=
  roll_le (n:=1) (m:=3) _ _ _ (fun _ => le_rfl) (fun _ _ => le_rfl)

def groupAt (w₀ : Axis U) (S : Slots U) (h : U) (v : Bool) (b : V l) :=
  test v (fun _ => Pulse.view b
    (fun i => do let u ← Pulse.read S.hub i; equal w₀ u h)
    (fun _ => ref false)) (fun _ => ref false)

def group (w₀ : Axis U) (S : Slots U) (h : U) (D : Axis (V l)) (M : List (V l)) := do
  let n ← length M
  let v ← lt 1 n
  mask D (groupAt w₀ S h v)

include c w in
theorem group_val (w₀ : Axis U) (D : Axis (V l)) :
    (group w₀ S h D M).val = star S h l := by
  ext v
  simp only [group,bind_val,lt,length_val,mask_val,Axis.mem_bits]
  rcases v with i|y
  · rw [star_left,← Crown.length (w:=w) (c:=c)]
    simp [groupAt,test_val,Pulse.view,Pulse.read,equal];omega
  simp [groupAt,test_val,Pulse.view]

theorem group_time (w₀ : Axis U) (S : Slots U) (h : U) (D : Axis (V l)) (M : List (V l)) :
    (group w₀ S h D M).time ≤ 12+M.length*10+D.len*16 := by
  have z (v : Bool) := mask_le D (p:=groupAt w₀ S h v) (n:=12) (by
    rintro (i|y) <;> cases v <;> simp [groupAt,test_time,Pulse.view,Pulse.read,equal])
  rw [group,bind_time,bind_time]
  have a := z (lt 1 (length M).val).val
  have b := length_time M
  simp only [lt] at *
  omega

def fringe (D : Axis (V l)) (H : Finset (V l)) :=
  Crag.selected D.indices fun i => do
    let v ← bit H i
    Pulse.neg v

theorem fringe_ok (D : Axis (V l)) : Fringe S h l (fringe D (star S h l)).val := by
  rw [fringe,Crag.selected_val]
  exact ⟨D.nodup.filter _,fun i => by simp [D.contains,neg_val,bit]⟩

theorem fringe_time (D : Axis (V l)) (H : Finset (V l)) :
    (fringe D H).time ≤ 3+D.len*25 :=
  Crag.selected_le (b:=7) (fun i => by simp [Pulse.neg,test_time,bit])

def dummy (D : Axis (V l)) :=
  mask D fun b => Pulse.view b (fun _ => ref false) (fun _ => ref true)

theorem dummy_ok (D : Axis (V l)) :
    (dummy D).val = aux l ∧ (dummy D).time ≤ 4+D.len*8 := by
  constructor
  · ext i;rcases i with i|i <;>simp [dummy,mask_val,D.mem_bits,Pulse.view,aux]
  exact mask_le D (n:=4) (by rintro (i|i) <;> exact le_rfl)

end
end FastLDMI.Heron
