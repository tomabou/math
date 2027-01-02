import NR15.Flag.TorchPay
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Torch
open NR53 NR53.Front NR53.Phys NR53.Phys.Bands Finset Module
open NR15.Run NR15.Tier NR15.Flag.Numerical
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}
open NR15.Flag.Ordered Ordered.Pale
open Fold.Wave
open NR53.Skew NR53.Skew.Hubs

abbrev Double (F : Type) := Bulk F × Mem ℕ
abbrev Place (F : Type) := Double F × ℕ
def useAt (u : Place F) : Target F := (u.1.1,u.2)
def pairRow (u : Place F) :=
  let w := useAt u
  emit (seats (selected w)) u.1.2 (original (wantAt w)) (seed w)
def paired (v : Double F) : Grid F := table (fun v => 2*size v.1.1) (fun _ _ => 0) pairRow v

variable {x : Cabinet F} {q : Fold.Slot x} {p₀ : Level.Sound N x}
    {s : Fin N → ℤ} {E : Pullback F N} {B : Plan F} {ξ ζ : Mem ℕ} {i₀ : Fin N}

theorem Certified.paired_eq (b : Certified x s E p₀ B)
    (keys : Function.Injective (fun i : Fin N => ξ i.val))
    (keys' : Function.Injective (fun i : Fin N => ζ i.val))
    (disj : ∀ i j : Fin N, ξ i.val ≠ ζ j.val) (h : i₀ ∈ region p₀ q c) :
    paired ((B,ξ),ζ) (code q.val c) (ξ i₀.val) = original (B,q.val,c) i₀.val ∧
    paired ((B,ξ),ζ) (code q.val c) (ζ i₀.val) = original (B,q.val,c) i₀.val := by
  rw [paired,table,tab_in _ _ b.coding]
  let a := ((B,ξ),code q.val c)
  have g := b.seats_code (ξ:=ξ) (q:=q) (c:=c)
  dsimp only [pairRow,useAt]
  constructor
  · have m : emit (seats (selected a)) ζ (original (wantAt a)) (seed a) (ξ i₀.val) =
        seed a (ξ i₀.val) := by
      refine scatter_off ?_
      intro j d e
      obtain ⟨z,l,h'⟩ := mem_image.mp (g.get d)
      exact disj i₀ z (e.trans (congrArg ζ h'.symm))
    rw [m]
    unfold a
    rw [seed,extract,emit_on g keys h,want_code]
  rw [emit_on g keys' h,want_code]

abbrev Block (F : Type) := Place F × Mem F × Mem F

theorem paid_pair {u : ι → Block F} (b : Budget T)
    (w : ∀ i, ((seats (selected (useAt (u i).1))).1:ℝ) ≤ T i) :
    Paid F u (fun i => emit (seats (selected (useAt (u i).1))) (u i).1.1.2
      (u i).2.1 (u i).2.2) T :=
  pay_emit (a₀:=fun v : Block F => v.1.1.2) (w:=fun v : Block F => v.2.1)
    (l:=fun v : Block F => v.2.2)
    (show Fixed F (fun v : Block F => seats (selected (useAt v.1))) by circuit)
    (by circuit) (by circuit) (by circuit) b w

theorem quick_pair : Quick F (fun v => width (useAt v)) (pairRow (F:=F)) := by
  have b := Quick.unit (fun v : Place F => width (useAt v))
  have h := (show Fixed F (useAt (F:=F)) by circuit).paid id b
  have w := h.seq (quick_seed.app b (fun _ => le_add_of_nonneg_right zero_le_one))
  have v := h.thenFixed (show Fixed F (wantAt (F:=F)) by circuit) b
  have u := v.seq (paid_original b (fun i => by
    simp only [id_eq,width,Nat.cast_add]
    linarith [Nat.cast_nonneg (α:=ℝ) (seats (selected (useAt i))).1]))
  exact (Paid.input.pair (u.pair w)).seq (paid_pair b (fun i => by
    simp only [id_eq,width,Nat.cast_add]
    linarith [Nat.cast_nonneg (α:=ℝ) (total (wantAt (useAt i)))]))

theorem paid_paired {u : ι → Double F} (b : Budget T)
    (w : ∀ i, ((work (u i).1):ℝ) ≤ T i) : Paid F u (paired ∘ u) T :=
  paid_table (show Fixed F (fun v : Double F => 2*size v.1.1) by circuit)
    (show Fixed F (fun _ : Double F => fun _ : ℕ => (0:F)) by circuit) quick_pair b w
end NR15.Flag.Aux.Torch
