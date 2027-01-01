import FastLDMI.Window.Motor.Leaf
import FastLDMI.Window.Crown.Mask

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Motion Conform Canopy
noncomputable section
namespace Motor
open Patch Foil MM
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {E J t : Finset V} {m σ : V → V} {owner : V → Option V} {q : V → ℤ}
  {l u θ c : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e d : ℕ}
  {C R T : V → Prop} {a : V → Twig V K} {p p' : Twig V K}
  {D : Decision V K} {order : List V} {b₀ : Bed V K} {κ : ℕ} {π : Foil.Plate V K} {ρ : V → V → MM.Result K}

def image (v : Axis V) (m : V → V) (E : Finset V) :=
  let y := Crown.kept v E
  let a := Crown.count v m y.value
  let z := Crown.mask v fun i => ⟨decide (0 < a.value i),steps [
    .read,.read,.read,.read,.jump,.write]⟩
  (⟨z.value,y.cost+a.cost+z.cost+steps [
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.write]⟩ : Result (Finset V))

theorem image_ok (v : Axis V) (m : V → V) (E : Finset V) :
    (image v m E).value = E.image m ∧ (image v m E).cost ≤ 100*(v.len+1) := by
  let l := Crown.kept v E
  let a := Crown.count v m l.value
  obtain ⟨p,b,s,y⟩ := Crown.kept_ok v E
  have c (j : V) : 0 < a.value j ↔ j ∈ E.image m := by
    have q : a.value j = (E.filter fun i => m i = j).card := by
      unfold a l
      rw [Crown.count_val,← List.sum_toFinset _ b,
        show (Crown.kept v E).value.toFinset = E by ext; simp [p]]
      simp
    rw [q,card_pos]
    simp [Finset.Nonempty,Finset.mem_image]
  obtain ⟨e,h⟩ := Crown.mask_ok v (fun i => ⟨decide (0 < a.value i),6⟩) (C:=E.image m)
    (fun i => by simpa using c i) (n:=6) (fun _ => le_rfl)
  refine ⟨e,?_⟩
  have k : a.cost ≤ _ := Crown.count_time v m l.value
  have u : l.value.length ≤ v.len := by rw [v.length_eq]; exact s.le.trans (card_le_univ _)
  change l.cost ≤ _ at y
  change l.cost+a.cost+(Crown.mask v fun i => ⟨decide (0 < a.value i),6⟩).cost+20 ≤ _
  omega

def joins (m : V → V) (D : Decision V K) :=
  (univ.filter fun i => m i ≠ m (D.group i)).image D.group

theorem joins_iff : h ∈ joins x.m D ↔ Many x D h := by
  simp only [joins,mem_image,mem_filter,mem_univ,true_and,Many]
  exact ⟨fun ⟨i,b,a⟩ => ⟨i,a,a ▸ b⟩, fun ⟨i,a,b⟩ => ⟨i,by rwa [a],a⟩⟩

def unions (v : Axis V) (m : V → V) (D : Decision V K) :=
  let t := Crown.mask v fun i => ⟨decide (m i ≠ m (D.group i)),steps [
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.jump,.write]⟩
  let s := image v D.group t.value
  (⟨s.value,t.cost+s.cost+steps [
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.write]⟩ : Result (Finset V))

theorem unions_ok (v : Axis V) (m : V → V) (D : Decision V K) :
    (unions v m D).value = joins m D ∧ (unions v m D).cost ≤ 130*(v.len+1) := by
  obtain ⟨e,a⟩ := Crown.mask_ok v (fun i => ⟨decide (m i ≠ m (D.group i)),12⟩)
    (C:=univ.filter fun i => m i ≠ m (D.group i)) (fun _ => by simp)
    (n:=12) (fun _ => le_rfl)
  unfold unions
  simp only [steps,List.length_cons,List.length_nil,Nat.reduceAdd,e]
  obtain ⟨p,h⟩ := image_ok v D.group (univ.filter fun i => m i ≠ m (D.group i))
  exact ⟨p,by omega⟩

end Motor

end
end FastLDMI.Gliding
