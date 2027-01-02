import NR15.Flag.OrderedLinked

/-! The first surviving correction is available at its original
small-circuit output wire. The order, price and hue tests all apply
to this same representative. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.TF
open NR53 NR15.Root.Flag NR15.Tier Finset Submodule Module
open scoped Classical
variable {F I J : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {w : Sequence I F} {tip : J → I} {ord : J → ℕ}
    {pos : J → Fin w.length} {s : I → ℤ}
    {i j n : ℕ} {p r : Fin w.length}
    {x y : I → F} {b t : ℤ}


open Roster
variable {K : Matrix I I F} {h : I → I} {f : I → F}
    {ρ : I → ℕ} {H : Finset I} {χ : I → Bool} {cost : I → ℤ}
    {e : I → ℕ} {a : ℕ} {q : I → I → F}
    {z : Roster.Sheet F} {key : J → ℕ}

namespace Linked
variable [Nonempty J] (l : Linked z e H w tip ord key pos)
    (g : Wires.Honors K h f ρ H e χ cost a w z.2.1 q z.2.2)
    {v : J}
local notation "c" => braid l g


theorem indexed : (c).Indexed key (data (view z)) where
  pairs := rfl
  loc _ u := (l.position u).symm
  val i u := by
    change mult (view z) i = Wires.factor z.2.1 (e (tip (l.item i)))
    rw [at_mult u,l.identify u]
    rfl
  inside := l.inside
  sorted := l.sorted

include g in
theorem complete (u : i < (c).n) : Finishes K h f w (tip ((c).item i)) :=
  g.finish (l.set _) (l.present u)

theorem amount (u : i < (c).n) :
    solid cost (cost (tip ((c).item i))) ((c).q i) :=
  g.amount _ (l.set _) (l.present u)

theorem hue {tone : Bool → ℤ} (u : i < (c).n) :
    solid (tone ∘ χ) (tone (χ (tip ((c).item i)))) ((c).q i) :=
  fun j d => congrArg tone (g.color _ (l.set _) (l.present u) j d)

theorem pricing (u : i < (c).n) :
    cost (tip ((c).item i)) = cost (tip ((c).item ((c).offset i))) :=
  (c).source_price (s:=cost) (price:=cost ∘ tip)
    (fun j => ⟨_,g.correct.cost j.val j.isLt⟩) (fun _ => l.amount g) u

theorem coloring {tone : Bool → ℤ} (u : i < (c).n) :
    tone (χ (tip ((c).item i))) = tone (χ (tip ((c).item ((c).offset i)))) := by
  have h : ∀ j, mono (tone ∘ χ) (emitted w j) :=
    fun j => ⟨tone (Wires.palette z.2.1.1 j.val),fun i t =>
      congrArg tone (g.correct.color j.val j.isLt i t)⟩
  exact (c).source_price (price:=tone ∘ χ ∘ tip) h (fun _ => l.hue g) u

theorem group (u : j < (c).stack.1) :
    lead (board z) j = e (tip ((c).route.entry j)) :=
  l.identify ((c).entries.bounds _ u)

theorem reference (u : j < (c).stack.1) :
    wire (board z) j = Wires.pointer z.2.1 (e (tip ((c).route.entry j))) := by
  rw [wire,l.group g u]
  rfl

theorem placed (v : J) :
    (board z).2.2.1 (key v) = j+1 ↔ j < (c).stack.1 ∧ (c).within j v :=
  (l.indexed g).slot_entry

theorem written (u : i < (c).n) :
    (board z).2.2.2 (key ((c).item i)) = (c).factor i := (l.indexed g).active u

include l g in
theorem unaltered (v : J) (b : ¬Wires.active z.2.1 (e (tip v))) :
    (board z).2.2.2 (key v) = 0 := by
  apply (l.indexed g).inactive
  intro i u d
  apply b
  rw [l.single d]
  exact l.present u

end Linked
end NR15.Flag.Ordered.TF
