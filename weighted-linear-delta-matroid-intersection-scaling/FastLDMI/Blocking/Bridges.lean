import FastLDMI.Blocking.Spray
import FastLDMI.Blocking.Indices

/-! End-to-end certificate for the active support wiring pass. -/

namespace FastLDMI.Blocking.Forest
open Sparse MM
open Sparse.Step (fee)

variable {K W : Type} [Field K] [DecidableEq K] {n : ℕ}
    {A : Fin n → Prop} {B : Mat K n} {C : Cols n}
    {L : List (Branch (Fin n) W)} {S : List (Tag n W)}

def bridgeRun (B : Mat K n) (C : Cols n) (S : List (Tag n W)) :
    Result (List (Link n W)) :=
  let p := panelRun K S
  let u := every n
  let t := spray B C p.value u.value
  ⟨t.value,p.cost+1+u.cost+1+t.cost⟩

theorem bridge_spec (b : Indexed A B C) (h : Labelled A B L S) :
    let r := bridgeRun B C S
    Sound B L r.value ∧
      (∀ i j, plies B (arcs L) i j → A i → A j → Chain A (arcs r.value) i j) ∧
      r.value.length ≤ L.length+mass C ∧
      r.cost ≤ 310*(1+L.length+n+mass C)*fee n := by
  obtain ⟨eq,cost⟩ := panelRun_spec K S
  rw [h.length] at cost
  obtain ⟨v,u⟩ := spray_spec b (panelRun K S).value (every n).value
  have le := every_bound n
  have f := fee_ge n
  have ok : Complete S (panelRun K S).value := eq.symm ▸ panel_complete S
  obtain ⟨safe,seed,arms,len⟩ := spreadList_props b h ok (every n).value
  have spread : Spread B C (panelRun K S).value
      (spreadList B C (panelRun K S).value (every n).value) :=
    ⟨seed,fun x => arms x (every_mem _ _)⟩
  dsimp only [bridgeRun]
  rw [v]
  refine ⟨safe,fun _ _ => spread.active b h ok,?_,?_⟩
  · rw [every_tally] at len
    exact len.trans (Nat.add_le_add_right (ok.length.trans_eq h.length) _)
  rw [every_tally,every_length] at u
  simp only [mass,mul_add,add_mul,mul_one,one_mul,mul_assoc] at cost le u ⊢
  omega

end FastLDMI.Blocking.Forest
