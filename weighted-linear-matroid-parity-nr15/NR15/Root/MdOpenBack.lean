import NR15.Root.MdOpenFrame
import NR15.Root.MdStowed
import NR15.Root.MdCycleTones
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Cargo
open NR53 NR53.Branched NR53.Branched.UpperFile
open NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Wedge.Spin.Deferred.Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR53.Postorder.Split
open NR53.Front (Pile)
open Finset Matrix Module Skew NR15.Root.Mid NR15.Root.Weave NR15.Root.Pivot
open NR15.Root.Rank NR15.Root.Slice NR15.Root.Needles
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Phys.Reader.Collect.Balance NR53.Repair.Actual.Forest
open NR53.Postorder.Split.Pages.Compressed NR15.Run
open scoped Classical symmDiff

variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {I : Type} [Fintype I] [DecidableEq I] {N H a b M m t u k : ℕ}
  {r p h : ℕ} {J : Selection p} {S S₀ : Selection r}
  {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h}
  {ι : Type*} {T : ι → ℝ} {δ : ℝ}
variable {B : Base I n} {D : I → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ : Fin n → ℤ}
  {Γ : I → Upper (Fin n)} {U : I → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {O : I → FamilyOut F (Fin n)} {l₀ : List I} {base : I → ℕ} {s σ : Fin n → Bool}
  {d c : Upper (Fin n)} {Q : FamilyOut F (Fin n)}
  {W K G : Form F (Fin n → F)} {ν : Replace.Packet F}
  {A₀ E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {Y : List (Fin n)} {Δ : Finset (Fin n)}
local notation "emb" => Function.Embedding.refl (Fin n)

variable {g f : Part F n} {x : Folio F}

open NR15.Flag.Macro.Migrate NR53.Wedge.Spin.Crop
variable {e : Fin n ≃ Fin n} {z₁ : Shelf F} {p₁ : Mem ℕ} {r₁ : Fin n → Fin n}
  {m₀ m₁ : Mem ℕ} {y₁ : Grid F} 


variable {d₀ : ℕ} {q q₁ : Mem ℕ}
open NR15.Cedar
open NR15.Flag.Macro NR15.Flag.Macro.Migrate
open NR53.Branched.Rescan.Period
open NR53.Wedge.Spin.Deferred.Nested.Cycle
variable {e' : Fin n ≃ Fin n} {rel₀ rel₁ : Fin n → Fin n → Prop}
  {P₀ : Parent F I n k rel₀} {P₁ : Parent F I n k rel₁}
  {j₀ : ℕ} {log : Binder F} {old : Mem Bool}
open NR15.Root.Solo
variable {task t₀ : Reprice.Task (Ordinary.Name p S₀) n}
  {P₃ : Parent F I n k (mates (Branched.layout task))}
  {P₄ : Parent F I n k (mates (Branched.layout t₀))}
  {D₁ : I → Act F n}

theorem open_order (a₀ : inside old P₀.base)
    (v : OpenFrame g d₀ N H a b M)
    (p : P₁.now g.shape g.owner g.fees (signs g.bits) log j₀ D)
    (u : Nested.Cycle.Bound e P₀ P₁) (hi : Indices e q q₁) :
    let y := thaw n old g.z.cut q q₁
    ∃ e' : Fin n ≃ Fin n, Indices e' y.1 y.2 ∧
      Nested.Cycle.FixedOn P₀.base (e'.trans e) ∧
      ∀ i j, e' i ∉ g.shape.hidden → e' j ∉ g.shape.hidden → (e' i < e' j ↔ i < j) := by
  have x : inside g.z.cut P₁.base := certified v.ready.ok p
  have h (i : Fin n) : g.z.cut i.val = old (e i).val := by
    apply Bool.eq_iff_iff.mpr
    rw [x i,a₀,u.base]
    rfl
  obtain ⟨e',t,m,s,r⟩ := thaw_ready hi h
  refine ⟨e',t,fun j i w => s i ((a₀ i).mpr ⟨j,w⟩),?_⟩
  have q₀ (i : Fin n) (u₀ : e' i ∉ g.shape.hidden) : old i.val = false := by
    rw [← m i]
    exact Bool.eq_false_iff.mpr (mt (v.ready.ok.virtual _).mp u₀)
  exact fun i j c d => r i j (q₀ i c) (q₀ j d)

namespace OpenFrame
variable (v : OpenFrame g d₀ N H a b M)
   (hi : Indices e q q₁)
include v hi
local notation "job₁" => (rewind n d₀ N H a b M q q₁ g.actual)

theorem fits : Fits (job₁) N H := (v.rearward hi).fits

set_option maxHeartbeats 1800000 in
theorem back (ord : ∀ i j, e i ∉ g.shape.hidden → e j ∉ g.shape.hidden → (e i < e j ↔ i < j)) :
    let y := backward (job₁)
    ∃ z c Q A₀,
    let g' := rotated g e z y.2.2 y.1.2.2 c Q A₀
    Flight g g' e g.cuts g.index ∧ FirstOn g'.bits g'.shape.hiddenᶜ ∧ Stowed g' N H a b M ∧
      g'.Watched y.2.1 ∧ g'.Left ∧ g'.actual = y.1 := by
  intro y
  obtain ⟨t,ξ,P,E,fr,tr,pr,ok,w,l⟩ := (v.rearward hi).back
  rw [← v.check] at t ok w l
  refine ⟨rear n d₀ q q₁ g.z (NR15.Flag.Macro.Migrate.seed n q q₁ g.z.old g.cuts g.index).transform,ξ,P,E,⟨t,fr,tr,pr,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,shifted (g:=g) (e:=e) t v.ready fr ok l,w,?_,rfl⟩
  · exact FirstOn.of_frame (s:=g.bits ∘ e) (e:=e) (d₀:=d₀)
      (congrArg (fun s => s ∘ e) v.check)
      (fun i a j b => ord i j (mt fr.hidden.mpr a) (mt fr.hidden.mpr b))
  exact partial_data t v.ready.tray.rated v.complete fr
    (fun i j a b => ord i j (mt fr.hidden.mpr a) (mt fr.hidden.mpr b))
    ok.tape ok.length v.sorted

end OpenFrame
end NR15.Root.Cargo
