import FastLDMI.DTree.Rapid.Project
import FastLDMI.DTree.Realize

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open Arms.Dag MM Online Slots
namespace Rapid
variable {R : Type} [Fintype R] [DecidableEq R]
    {p : Online.Layout g T R} {d w : Finset I} {j : I} {l l₁ l₂ : List I}
    {g₀ : Kernels} {ε S T' C D U : ℝ} {m n k : ℕ}
    {c : Slots.Chart g T K R} {r r₁ r₂ : Replies g K}
    {post : Post g K} {fee : Fee g K} {ask : Children g K}
    {Z Z₁ Z₂ : LDMI.Mat (Slots T I R) K}

variable [DecidableEq K] {W : Window (Slots T I R) K} {s : Finset (Slots T I R)}

open Arms.Finish
variable {A : LDMI.Mat (Slots T I R) K} {z : Heads g} {ψ : R → V} {H : ℝ}

/-! # Realizing one trial selection on a dense node -/

def realize (x : Split g) (v : Index V) (u : Index I) (g₀ : Kernels)
    (a z : Heads g) (E : Matrix Bool Bool K) (F : Matrix Bool V K) (B : Matrix V V K)
    (w : Finset I) (h : V) (ask : Children g K) :=
  let c := x.configure u
  let y := Rapid.project v u c.value.1 c.value.2 g₀ a z (x.decode h) E F B x.major w h ask
  (⟨y.value,c.cost+y.cost+steps [.read,.read,.jump,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.jump,.write]⟩ : Result (Answer V K))

set_option maxHeartbeats 800000 in
theorem realize_ok {E : Matrix Bool Bool K} {F : Matrix Bool V K}
    (real : MM.Realizes g₀ ε S T' C D)
    (sc : Quote C D ε (6*(Fintype.card V+1)) U H) (x : Split g)
    (v : Index V) (u : Index I) (h : V) (t : Alt E) (q : Alt B) (r : Best a z E F B)
    (rs : ∀ i, Pays post fee ask i (dummy K z i)) (f : Default a w post fee) (e : Empty a w post) :
    let y := Rapid.realize x v u g₀ a z E F B w h ask
    ∃ j, Witness a E F B h post j y.value ∧
      (y.cost:ℝ) ≤ Split.feeAt H (small g) (Fintype.card V) 0 (y.value.chosen.card+w.card) +
        ∑ i, fee i (j i) := by
  let c := x.configure u
  let y := Rapid.project v u c.value.1 c.value.2 g₀ a z (x.decode h) E F B x.major w h ask
  have b : small g ≤ Fintype.card V := by rw [small]; omega
  have k : c.value.2.slots.len ≤ 6*(small g+1) := x.configure_slots u a
  obtain ⟨j,p,o⟩ := Rapid.project_ok (p:=c.value.2) (j:=x.major) (ψ:=x.decode h) (post:=post) (ask:=ask) (fee:=fee) (w:=w) real (sc.smaller real (k.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ b)))) v u c.value.1 h
    t q r (x.valid u h) rs f e
  have m := Split.feeAt_ge (M:=0) (k:=y.value.chosen.card+w.card) sc.large k b
  have s : ((c.cost+20:ℕ):ℝ) ≤ ((400*(small g+1)+20:ℕ):ℝ) :=
    Nat.cast_le.mpr (Nat.add_le_add_right (x.configure_cost u a) _)
  refine ⟨j,p,?_⟩
  change ((c.cost+y.cost+20:ℕ):ℝ) ≤ Split.feeAt H _ _ _ (y.value.chosen.card+w.card) + _
  change (y.cost:ℝ) ≤ bill H _ _ _ (y.value.chosen.card+w.card) + ∑ i, fee i (j i) at o
  rw [add_right_comm c.cost y.cost 20,Nat.cast_add]
  refine (add_le_add s o).trans ?_
  rw [← add_assoc]
  exact add_le_add m le_rfl

end Rapid

end
end FastLDMI.DTree
