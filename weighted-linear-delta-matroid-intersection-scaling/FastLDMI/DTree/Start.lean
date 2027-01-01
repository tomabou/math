import FastLDMI.DTree.Local

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Opening the initial chart and measuring a block length -/

open Arms.Dag Arms.Finish MM
namespace Online
open Slots
variable {R : Type} [Fintype R] [DecidableEq R] {d w : Finset I} {j : I}
    {b s m n : ℕ} {g₀ : Kernels} {ε S T' C D : ℝ} {l : List I}
    {c : Slots.Chart g T K R}

variable {p : Layout g T R} {x y : State g T K R}


def select (d : Finset I) : Slots T I R → Result Bool
  | inl (inl _) => ⟨true,steps [.read,.jump,.read,.jump,.write]⟩
  | inl (inr (inl i)) | inl (inr (inr i)) =>
    ⟨decide (i ∈ d),steps [.read,.jump,.read,.jump,.read,.jump,.read,.read,.write]⟩
  | inr _ => ⟨false,steps [.read,.jump,.write]⟩

def selectAll (u : Index (Slots T I R)) (d : Finset I) :=
  let r := u.fill false (select d)
  (⟨Blocking.Emit.bits r.value,r.cost+steps [.read,.read,.jump,.write]⟩ : Result (Finset _))

omit [Fintype I] [Fintype T] [Fintype R] [DecidableEq T] [DecidableEq R] in
theorem select_time (d : Finset I) (i : Slots T I R) : (select d i).cost ≤ 9 := by
  rcases i with (_|(_|_))|_ <;> simp [select,steps]

theorem selectAll_spec (u : Index (Slots T I R)) (d : Finset I) :
    (selectAll u d).value = mask T R d ∅ ∧
    (selectAll u d).cost ≤ 12+16*u.len := by
  obtain ⟨v,t⟩ := u.fill_spec false (select d) _ (fun _ => rfl) (select_time d)
  refine ⟨?_,by simp only [selectAll,steps,List.length_cons,List.length_nil];omega⟩
  ext i
  rw [selectAll]
  dsimp only
  rw [v,Blocking.Emit.bits_mem]
  rcases i with (i|(i|i))|(i|i)
  · have m : inl (inl i) ∈ mask T R d ∅ :=
      mem_image_of_mem (index R ∅) (show inl i ∈ window T d by simp [window])
    simp [select,m]
  · change decide (i ∈ d) = true ↔ index R ∅ (hub T i) ∈ mask T R d ∅
    rw [Slots.mem,hub_mem,decide_eq_true_eq]
  · change decide (i ∈ d) = true ↔ old T R i ∈ mask T R d ∅
    simp
  · change false = true ↔ Slots.fresh T R i ∈ mask T R d ∅
    simp
  change false = true ↔ raw T I i ∈ mask T R d ∅
  simp

omit [Fintype I] [Fintype R] in
theorem mask_size (T R : Type) [Fintype T] [DecidableEq T] [DecidableEq R]
    (d w : Finset I) : (mask T R d w).card = Fintype.card T + 2*d.card := by
  rw [mask,card_image_of_injective _ (injective R w),window,axes,card_disjSum,
    card_disjSum,card_univ,two_mul]

variable [DecidableEq K]

def start (p : Layout g T R) (g₀ : Kernels) (d : Finset I)
    (A : LDMI.Mat (Slots T I R) K) (y : Replies g K) : Result (ℕ × State g T K R) :=
  let s := selectAll p.slots d
  let n := Blocking.Emit.Seq.count p.slots.list
  let b := width n.value n.value
  let r := Index.run g₀ p.slots A s.value
  let t := Buffer.start p.slots r.value.2
  ⟨(b.value,⟨t.value,y⟩),s.cost+n.cost+b.cost+r.cost+t.cost+steps
    [.read,.read,.jump,.read,.read,.jump,.read,.read,.jump,.read,.read,.read,.read,
      .jump,.read,.read,.read,.jump,.read,.read,.read,.write,.write,.write]⟩

end Online

end
end FastLDMI.DTree
