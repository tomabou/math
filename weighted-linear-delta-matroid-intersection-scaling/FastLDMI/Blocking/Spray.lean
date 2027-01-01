import FastLDMI.Blocking.PanelCode

/-!
Distribute at most one wire over each nonzero active entry. At a shared
column only its selected incident wire is used to scan that column.
-/

namespace FastLDMI.Blocking.Forest
open Sparse MM Root
open Sparse.Step (fee)

variable {K W : Type} [Field K] [DecidableEq K] {n : ℕ}
    {A : Fin n → Prop} {B : Mat K n} {C : Cols n}
    {L : List (Branch (Fin n) W)} {S : List (Tag n W)} {z : Pins n W}

def spray (B : Mat K n) (C : Cols n) (z : Pins n W) :
    List (Fin n) → Result (List (Link n W))
  | [] => ⟨z.1,2+1⟩
  | x::xs =>
    let r := spray B C z xs
    let i := lookup z.2 x
    let c := lookup C x
    match i.value with
    | none => ⟨r.value,2+2+1+r.cost+1+i.cost+c.cost+2+1⟩
    | some w =>
      let u := pass starCode (B,w) r.value c.value.2
      ⟨u.value,2+2+1+r.cost+1+i.cost+c.cost+2+1+2+1+1+u.cost⟩

def spreadList (B : Mat K n) (C : Cols n) (z : Pins n W) :
    List (Fin n) → List (Link n W)
  | [] => z.1
  | x::xs => match z.2 x with
    | none => spreadList B C z xs
    | some w => (C x).2.map (star B w) ++ spreadList B C z xs

theorem spray_spec (h : Indexed A B C) (z : Pins n W) (P : List (Fin n)) :
    (spray B C z P).value = spreadList B C z P ∧
    (spray B C z P).cost ≤ (1+4*P.length+301*tally P (fun x => (C x).1))*fee n := by
  have f := fee_ge n
  have u {V : Type} (c : Fin n → V) (i : Fin n) : (lookup c i).cost ≤ fee n :=
    (lookup_le c i).trans (by unfold fee Core.fee; have := price_le n; omega)
  induction P with
  | nil => exact ⟨rfl,by simp [spray]; omega⟩
  | cons x xs ih =>
    obtain ⟨eq,le⟩ := ih
    have p := u z.2 x
    have t := u C x
    have ex : (lookup z.2 x).value = z.2 x := rfl
    have ec : (lookup C x).value = C x := rfl
    simp only [spray,ex,ec,spreadList,tally_cons,List.length_cons]
    cases z.2 x with
    | none =>
      exact ⟨eq,by simp only [mul_add,add_mul,mul_one,one_mul,mul_assoc] at le ⊢; omega⟩
    | some w =>
      obtain ⟨a,c⟩ := pass_spec starCode (B,w) (spray B C z xs).value (C x).2
      have k := starSize (K := K) (n := n) (W := W)
      have t' : (pass starCode (B,w) (spray B C z xs).value (C x).2).cost ≤
          (1+301*(C x).1)*fee n := by
        rw [h.length]; apply c.trans; gcongr; omega
      constructor
      · simp only [a,starValue]
        rw [eq]
        generalize (C x).2 = M
        clear a c
        induction M <;> simp_all only [List.foldr_cons,List.foldr_nil,List.map_cons,
          List.map_nil,List.cons_append,List.nil_append]
      simp only [mul_add,add_mul,mul_one,one_mul,mul_assoc] at t' le ⊢
      omega

theorem spreadList_props (b : Indexed A B C) (h : Labelled A B L S) (c : Complete S z)
    (P : List (Fin n)) :
    let H := spreadList B C z P
    Sound B L H ∧ z.1 ⊆ H ∧ (∀ x ∈ P, ∀ w, z.2 x = some w →
      ∀ i ∈ (C x).2, star B w i ∈ H) ∧
    H.length ≤ z.1.length + tally P (fun x => (C x).1) := by
  induction P with
  | nil =>
    exact ⟨fun w hw => (h.core ((c.listed w).mp hw)).2.2,List.Subset.refl _,by simp,le_rfl⟩
  | cons x xs ih =>
    obtain ⟨sound,init,arms,len⟩ := ih
    simp only [spreadList,List.forall_mem_cons,tally_cons]
    cases e : z.2 x with
    | none =>
      exact ⟨sound,init,⟨by simp,arms⟩,by simp only []; omega⟩
    | some w =>
      obtain ⟨hx,k⟩ := c.valid x w e
      have a : Sound B L ((C x).2.map (star B w)) := by
        intro u hu
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
        exact (h.core k).2.2.star hx ((b.mem i x).mp hi).2
      refine ⟨a.append sound,fun _ h => List.mem_append_right _ (init h),⟨?_,?_⟩,?_⟩
      · intro u eq i hi
        cases eq
        exact List.mem_append_left _ (List.mem_map.mpr ⟨i,hi,rfl⟩)
      · intro u hu v ev i hi
        exact List.mem_append_right _ (arms _ hu _ ev i hi)
      simp only [List.length_append,List.length_map,b.length]
      simp only [b.length] at len
      omega

end FastLDMI.Blocking.Forest
