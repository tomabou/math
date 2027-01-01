import FastLDMI.DTree.Rapid.Execute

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

/-! # Dense realization and projection of one answer -/

def project (v : Index V) (u : Index I) (o : Index (Axes Bool I))
    (p : Online.Layout g Bool R) (g₀ : Kernels)
    (a z : Heads g) (ψ : R → V) (E : Matrix Bool Bool K) (F : Matrix Bool V K)
    (B : Matrix V V K) (j : I) (w : Finset I) (h : V) (ask : Children g K) :=
  let x := execute u o p g₀ a z ψ E F B j w ask
  let y := save v o a h x.value.1 x.value.2
  (⟨y.value,x.cost+y.cost+steps [.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.jump,.read,.read,.read,.read,.read,.read,.read,
    .read,.jump,.read,.write]⟩ : Result (Answer V K))

theorem project_ok {p : Online.Layout g Bool R} {E : Matrix Bool Bool K} {F : Matrix Bool V K}
    (real : MM.Realizes g₀ ε S T' C D)
    (sc : Quote C D ε p.slots.len U H) (v : Index V) (u : Index I)
    (o : Index (Axes Bool I)) (h : V) (t : Alt E) (q : Alt B)
    (r : Best a z E F B) (ps : ∀ i ≠ j, ∀ x, ψ (p.lookup i x) = x.val)
    (rs : ∀ i, Pays post fee ask i (dummy K z i)) (f : Default a w post fee) (e : Empty a w post) :
    let y := project v u o p g₀ a z ψ E F B j w h ask
    ∃ x, Witness a E F B h post x y.value ∧
      (y.cost:ℝ) ≤ bill H p.slots.len (Fintype.card V) 0 (y.value.chosen.card+w.card) +
        ∑ i, fee i (x i) := by
  let d := agenda j a z w
  let x := execute u o p g₀ a z ψ E F B j w ask
  let y := save v o a h x.value.1 x.value.2
  obtain ⟨s₀,s₁,s₂,k₀,r₀⟩ := Rapid.execute_ok real sc u o t q r.1 ps (w:=w) (fun i _ => rs i)
  obtain ⟨a₀,a₁⟩ := s₂.all f
  obtain ⟨b,c,b₀,b₁⟩ := s₂.stored
  have s₃ : Stage a E F B b x.value.2.action x.value.2.lights c x.value.1 := by
    rw [show x.value.2.action = _ from s₀,show x.value.2.lights = _ from s₁]; exact b₁
  obtain ⟨e₀,e₁,r₁⟩ := save_ok v o h x.value.2 t q s₃
  have m := Online.mass t q r e a₀ b₁.active.ready j
  have o₀ := (fits u o p).2
  have b₂ : x.value.1.table.patches.length ≤ 0 := by
    rw [show x.value.1.table.patches = _ from k₀]; exact le_rfl
  have x₀ := apply_bill (A:=Fintype.card V) sc.large o₀ b₂ m
  rw [Fintype.card_bool] at r₀
  have c₀ : y.cost+25 ≤ 100+44*Fintype.card V+(42+26*x.value.1.table.patches.length)*o.len :=
    by change y.cost ≤ _ at r₁; omega
  have c₁ := Nat.cast_le (α:=ℝ) |>.mpr c₀
  refine ⟨x.value.1.replies,⟨a₀,b₁.active.ready,e₀,e₁⟩,?_⟩
  change ((x.cost+y.cost+25:ℕ):ℝ) ≤ bill H _ _ _ (y.value.chosen.card+w.card) +
    ∑ i, fee i (x.value.1.replies i)
  rw [show y.value.chosen = _ from e₀]
  change (x.cost:ℝ) ≤ stageFee H _ _ _ 2 d.card +
    ∑ i ∈ d, fee i (x.value.1.replies i) at r₀
  change (∑ i ∈ d, fee i (x.value.1.replies i)) ≤ ∑ i, fee i (x.value.1.replies i) at a₁
  change stageFee H _ _ _ 2 d.card + _ ≤ bill H _ _ _
    ((choices x.value.1.replies).card+w.card) at x₀
  rw [Nat.cast_add,Nat.cast_add]
  rw [Nat.cast_add] at c₁
  linarith only [r₀,c₁,x₀,a₁]

end Rapid

end
end FastLDMI.DTree
