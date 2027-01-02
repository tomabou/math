import NR15.Stairs.Birth
import NR15.Root.MdFolioQualify
import NR15.Blank.Depth
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Stairs


open NR53 NR15.Tenure
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n p k i j u v x y s t l r : ℕ}
  {c e : Mem ℕ}

open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Deferred.Nested.Cycle
open NR53.Wedge.Recover NR53.Branched NR53.Branched.UpperFile
open NR15.Root NR15.Root.Cargo NR15.Flag.Lobby
variable [NeZero n] {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {h : Pitch} {g f z y₀ : Part F n} {φ ψ : Fin n ≃ Fin n}
  {a b d : Fin n → Fin n → Prop}
  {P : Parent F I n k a} {Q : Parent F I n k b} {R : Parent F I n k d}

open NR15.Root.Mid NR15.Root.Pivot NR53.Wedge.Spin.Deferred.Nested.Cut.Chime
variable {k₀ : ℕ} {O : Parent F J n k₀ a}
  {base : I → ℕ} {stub : TagBase F} {active : Mem Bool} {flags : Mem ℕ}
  {book₀ : Binder F} {D₀ : J → Act F n} {m : ℕ} {old hot cold : Part F n}


open NR53.Wedge.Spin.Deferred.Ledger.Masks NR53.Wedge.Spin.Deferred.Ledger.Masks.Palette
variable {u₁ : I → Act F n} {mask : Mem Bool} {Δ : Finset (Fin n)} {log : Binder F}
    {X₀ X₁ : Grid F} {Y : List (Fin n)}

namespace Usable
variable (us : Usable h c i g) (v₁ : Stowed g h.N h.H h.a h.b (h.width (i+1)))
include us v₁

theorem shade (ht : h.depth i ≤ h.width (i+1)*h.width (i+1)) :
    Shaded g (h.width (i+1)) :=
  fun j m => (us.low.shaded v₁.bound.pos j m).trans ht

theorem depth (q : i ≤ h.d) :
    Slice.Depth n g.chart (Weave.marked h.N h.H h.b g.bits g.chart) (h.depth i) :=
  us.low.marked v₁.bound.pos (by have := h.sizes q;omega)

variable (q : i ≤ h.d) (h₀ : h.Valid) (l₁ : Narrow h i f)
include q h₀ l₁

theorem before (ht : i < h.d → h.span (i+1) ≤ h.width (i+1)*h.width (i+1)) :
    h.width (i+1) = h.H ∨ ∃ t k, Slice.Depth n g.chart (Weave.marked h.N h.H h.b g.bits g.chart) t ∧
      Slice.Depth n f.chart (Weave.marked h.N h.H h.b f.bits f.chart) k ∧
      t+k ≤ h.width (i+1)*h.width (i+1) := by
  rcases q.eq_or_lt with e|e
  · left; simp [Pitch.width,e]
  refine .inr ⟨_,_,us.depth v₁ q,l₁ e,le_trans ?_ (ht e)⟩
  unfold Pitch.depth Pitch.span
  have := h₀.next i
  omega

theorem after
    (v₂ : Cargo.Reserve P base stub h.N h.H h.a h.b (h.width (i+1)) f active flags)
    (ans : Shown P u₁ t g f z base log stub mask Δ X₀ X₁ Y) :
    Slice.Depth n z.chart (Weave.marked h.N h.H h.b z.bits z.chart)
      (if i = h.d then h.H*h.H else h.span (i+1)) ∨
    h.H*h.H ≤ (if i = h.d then h.H*h.H else h.span (i+1)) := by
  rcases q.eq_or_lt with e|e
  · exact .inr (by simp [e])
  have m := v₁.level v₂.ready (x:=dossier n g.z f.z log stub mask) ⟨rfl,rfl,rfl,rfl⟩
    (ans.stain v₂.price) (us.depth v₁ q) (l₁ e)
  left
  intro j
  refine (m j).trans ?_
  rw [ite_eq_right e.ne]
  unfold Pitch.depth Pitch.span
  have := h₀.next i
  omega

end Usable
end NR15.Stairs

