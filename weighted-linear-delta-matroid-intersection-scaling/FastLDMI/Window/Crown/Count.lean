import FastLDMI.Window.Crown.Ranks
import FastLDMI.Tier.Traverse.Sizes

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open MM Arms.Dag
noncomputable section
namespace Crown
variable {V K : Type} [DecidableEq V]
  {i j h k p : V} {C H J D : Finset V} {m g : V → V} {l z : List V}
  {n u : ℕ} {v : Axis V}

def kept (v : Axis V) (C : Finset V) :=
  Session.Add.choose (fun i => ⟨decide (i ∈ C),steps [.read,.read,.read]⟩) v.indices

theorem kept_ok (v : Axis V) (C : Finset V) :
    let y := kept v C
    (∀ i, i ∈ y.value ↔ i ∈ C) ∧ y.value.Nodup ∧ y.value.length = C.card ∧
      y.cost ≤ 3+12*v.len := Session.Add.choose_ok v C _ (n:=3) (by simp) (fun _ => le_rfl)

open Tier.Traverse

def count (v : Axis V) (m : V → V) (l : List V) :=
  let init := Pulse.tab v fun _ => Pulse.ref (0 : ℕ)
  let y := Pulse.roll l (Pulse.read m) init.val increment
  (⟨y.val,init.time+y.time+steps [.read,.read,.read,.read,.read,.write]⟩ : Result (V → ℕ))

theorem count_time (v : Axis V) (m : V → V) (l : List V) :
    (count v m l).cost ≤ 13+v.len*5+l.length*25 := by
  have i := Pulse.tab_le v (p:=fun _ => Pulse.ref (0 : ℕ)) (n:=1) (fun _ => le_rfl)
  have p (j : V) (x : V → ℕ) : (increment j x).time ≤ 16 := by
    simp [increment,Pulse.read,Pulse.plus,Pulse.put]
  have y := Pulse.roll_le l (p:=Pulse.read m) (Pulse.tab v fun _ => Pulse.ref (0 : ℕ)).val increment
    (n:=3) (fun _ => le_rfl) p
  simp only [count,steps,List.length_cons,List.length_nil] at *
  omega

theorem count_val (v : Axis V) (m : V → V) (l : List V) (j : V) :
    (count v m l).value j = (l.map (fun i => if m i = j then 1 else 0)).sum := by
  induction l with
  | nil => simp [count,Pulse.roll_val,Pulse.tab_val]
  | cons i l ih =>
    simp only [count,Pulse.roll_val,List.foldr_cons,List.map_cons,List.sum_cons,increment_val,
      Pulse.read] at *
    exact congrArg (_+·) ih

theorem count_ok (v : Axis V) (m : V → V) (C : Finset V) (j : V) :
    (count v m (kept v C).value).value (m j) = (part C m j).card := by
  obtain ⟨p,y,_⟩ := kept_ok v C
  rw [count_val,← List.sum_toFinset _ y,
    show (kept v C).value.toFinset = C by ext; simp [p]]
  simp [part]

end Crown

end
end FastLDMI.Gliding
