import NR53.WideLabUpperColor
import NR53.RemapAll

/-! Recover all visible slot matrices with the same remapping code. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Contacts.Remap
open Finset Nested Postorder PartialMove Elim
variable {F : Type} [Field F] [DecidableEq F] {x : Work F}
  {o a b m n : ℕ} {D : Grid F}
open Wedge Wedge.Spin Skew
variable {I : Type} [Fintype I] [DecidableEq I] {e : I ≃ Fin x.width}
  {i j k : I} {L : Set I} {K A H : Form F (I → F)} {g : ℕ → Form F (I → F)}
  {v : I → F} {α : Spin.Structure I} {P₀ : FamilyOut F I} {r : Bool}
  {A₀ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {π p s : I → ℤ}
namespace Work
open Wedge.Spin.Deferred
variable {ρ : I → I} {α₀ : Upper I}

theorem upperGuide (z : x.Placed e L)
    (t : Upper.Taped (x.file e).Known r 0 α₀ ρ π p (x.color e) P₀ A₀)
    (c : x.count = α₀.nodes) (f : α₀.zone ⊆ L) : x.Guide e L := by
  constructor
  · exact z
  · apply Postorder.sound (e:=e) (L:=α₀.zone)
    have u := t.span
    rw [zero_add,← c] at u
    exact u
  intro o d
  obtain ⟨j,h,q,w,u⟩ := t.colors (Nat.zero_le o) (by rw [zero_add,← c]; exact d)
  refine ⟨j,f h,q,w,fun i v => ?_⟩
  by_cases g : i = j
  · rw [g]
  have m : (x.file e).col o i ≠ 0 := by
    intro b
    exact v (by simp [offset,b,Skew.axis,Ne.symm g])
  have k := (u _ m).2
  cases a : x.bit e j <;> cases b : x.bit e i <;> simp [color,a,b] at k ⊢

theorem upperSaved (z : x.Placed e L) (f : α₀.zone ⊆ L)
    (t : Upper.Kept (x.file e).Known r 0 α₀ ρ π p (x.color e) P₀ A₀)
    (c : x.count = α₀.nodes) (v : x.Starts e L (forestForm H A₀)) (b : Blank α₀.full H) :
    Upper.Routed (x.file e) (x.Saved e L) r 0 α₀ ρ π p (x.color e) P₀ A₀ ∧
      x.Saved e L x.count Set.univ H := by
  have d := upperGuide z t.taped c f
  obtain ⟨a,g⟩ := t.routes c b
  have u := (x.file e).follows_motion (forestForm H A₀)
  have m : x.Fits e L x.view ((x.file e).motion (forestForm H A₀) 0) := z.initial v
  constructor
  · apply a.map
    intro o h J A y q
    exact d.saved m u h.le (fun i => (covered (x:=x) (e:=e) h).trans (y i)) q
  exact d.saved m u le_rfl (fun i => iff_of_true (.inl rfl) (Set.mem_univ i)) g

end Work
end NR53.Contacts.Remap
