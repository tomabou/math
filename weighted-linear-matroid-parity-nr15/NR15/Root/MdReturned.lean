import NR15.Root.MdConfiguration
import NR15.Root.MdRoster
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

abbrev BundleBack (F : Type) := (Pivot.Scroller F × Grid F) × Binder F

def settle (j : Rig F) (log : Binder F) : BundleBack F :=
  (((backward j).1,(backward j).2.1),Nested.Cycle.book j.width j.direct j.back log)

def unroll (n d₀ N H a b M : ℕ) (old : Mem Bool) (q q₁ : Mem ℕ)
    (x : Pivot.Scroller F) : Rig F :=
  let y := thaw n old x.1.cut q q₁
  rewind n d₀ N H a b M y.1 y.2 x

set_option maxHeartbeats 1800000 in
theorem returned (a₀ : inside old P₀.base)
    (v : Active g d₀ N H a b M)
    (p₀ : Config task A w L P₃ D J S log j₀ g)
    (u : Nested.Cycle.Bound e P₀ P₃) (hi : Indices e q q₁) :
    let y := thaw n old g.z.cut q q₁
    let bill := unroll n d₀ N H a b M old q q₁ g.actual
    let out := settle bill log
    Fits bill N H ∧
    ∃ (e' : Fin n ≃ Fin n) (g' : Part F n) (D₁ : I → Act F n),
      Indices e' y.1 y.2 ∧ Nested.Cycle.FixedOn P₀.base (e'.trans e) ∧
      Config (shift e' task) A w L P₀ D₁ J S out.2 j₀ g' ∧
      Stowed g' N H a b M ∧ g'.Watched out.1.2 ∧ g'.Left ∧
      g'.actual = out.1.1 ∧ P₀.due D₁ = P₃.due D := by
  intro y bill out
  obtain ⟨e',idx,fixed,ord⟩ := prepare_order a₀ v p₀.stock u hi
  obtain ⟨z,c,P,E,fr,tr,pr,h,t,part,m⟩ := v.back idx ord
  let g' := rotated g e' z (backward bill).2.2 (backward bill).1.2.2 c P E
  obtain ⟨P₅,D₁,cb,cf,fee⟩ := p₀.project (z₁:=z) (y₁:=(backward bill).2.2)
    (p₁:=(backward bill).1.2.2) idx fr tr h.ok.tape.clean.build
  obtain ⟨same,s⟩ := cf.rewind (u.trans cb) fixed
  exact ⟨v.fits idx,e',g',D₁,idx,fixed,same,h,t,part,m,s.symm.trans fee⟩

end NR15.Root.Cargo
