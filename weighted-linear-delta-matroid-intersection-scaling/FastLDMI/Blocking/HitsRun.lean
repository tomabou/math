import FastLDMI.Blocking.Hit
import FastLDMI.Blocking.ReferenceCode

/-! A charged row pass, with costs bounded by its own number of entries. -/

namespace FastLDMI.Blocking.Forest
open Root Sparse MM
open Sparse.Step (fee)

variable {K W : Type} [Field K] [DecidableEq K] {n : ℕ}
    {A : Fin n → Prop} {B : Mat K n} {L : List (Branch (Fin n) W)}
    {S : List (Tag n W)} {R : Index n W}

def hitRun (B : Mat K n) (R : Index n W) (i x : Fin n) : Result (Option (Link n W)) :=
  let c := lookup R x
  let t := probe possibleCode (B,i) c.value
  match t.value with
  | none => ⟨none,c.cost+2+1+t.cost+2+1⟩
  | some e =>
    let w := winCode.run ((B,i),e)
    match w.value with
    | none => ⟨none,c.cost+2+1+t.cost+2+1+4+w.cost+2+1⟩
    | some j => ⟨some ((i,j),(e.1,e.2.1)),c.cost+2+1+t.cost+2+1+4+w.cost+2+1+3+6+2⟩

theorem hitRun_spec (B : Mat K n) (R : Index n W) (i x : Fin n) :
    (hitRun B R i x).value = hit B R i x ∧
    (hitRun B R i x).cost ≤ 1100*(1+(rejected B R i x).length)*fee n := by
  have p := probe_spec possibleCode (B,i) (R x)
  dsimp only at p
  simp only [possibleValue] at p
  have k := possibleSize (K := K) (n := n) (W := W)
  have q : (probe possibleCode (B,i) (R x)).cost ≤
      504*(1+(rejected B R i x).length)*fee n := by
    apply p.2.trans
    unfold rejected; gcongr; omega
  have f := fee_ge n
  have u : (lookup R x).cost ≤ fee n :=
    (lookup_le R x).trans (by unfold fee Core.fee; have := price_le n; omega)
  simp only [hitRun,show (lookup R x).value = R x from rfl,p.1,hit]
  cases (R x).find? (possible B i) with
  | none =>
    exact ⟨rfl,by simp only [mul_add,mul_one,add_mul,mul_assoc] at q ⊢; omega⟩
  | some e =>
    have w : (winCode.run ((B,i),e)).cost ≤ 500*fee n :=
      (winCode.cost _).trans (Nat.mul_le_mul_right _ winSize)
    simp only [Step.value,winValue]
    cases winner B i e <;>
      exact ⟨rfl,by simp only [mul_add,mul_one,add_mul,mul_assoc] at q ⊢; omega⟩

def hitsRun (B : Mat K n) (R : Index n W) (i : Fin n) (H : List (Link n W)) :
    List (Fin n) → Result (List (Link n W))
  | [] => ⟨H,3⟩
  | x::xs =>
    let a := hitRun B R i x
    let t := hitsRun B R i H xs
    match a.value with
    | none => ⟨t.value,2+2+1+a.cost+1+t.cost+2+1⟩
    | some u => ⟨u::t.value,2+2+1+a.cost+1+t.cost+2+1+3⟩

theorem hitsRun_aux (B : Mat K n) (R : Index n W) (i : Fin n) (H : List (Link n W))
    (U : List (Fin n)) :
    let r := hitsRun B R i H U
    r.value = hits B R i U ++ H ∧ r.cost ≤
      (1+1101*U.length+1100*tally U (fun x => (rejected B R i x).length))*fee n := by
  have f := fee_ge n
  induction U with
  | nil => exact ⟨rfl,by simp [hitsRun]; omega⟩
  | cons x xs ih =>
    obtain ⟨v,c⟩ := hitRun_spec B R i x
    obtain ⟨u,l⟩ := ih
    unfold hits at *
    simp only [hitsRun,v,u,List.filterMap_cons,List.length_cons,tally_cons]
    cases hit B R i x <;> exact ⟨rfl,by
      simp only [mul_add,mul_one,add_mul,mul_assoc,one_mul] at c l ⊢
      omega⟩

theorem hitsRun_spec (b : Labelled A B L S) (k : References A B S R) (d : Induced S)
    (i : Fin n) (U : List (Fin n)) (support : ∀ x, x ∈ U ↔ B i x ≠ 0)
    (uniq : U.Nodup) (H : List (Link n W)) :
    let r := hitsRun B R i H U
    r.value = hits B R i U ++ H ∧ r.cost ≤ (1+3301*U.length)*fee n := by
  obtain ⟨v,c⟩ := hitsRun_aux B R i H U
  have z := rejected_count b k d U uniq support
  exact ⟨v,c.trans (Nat.mul_le_mul_right _ (by omega))⟩

end FastLDMI.Blocking.Forest
