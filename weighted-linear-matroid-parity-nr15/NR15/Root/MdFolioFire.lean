import NR15.Root.MdFolioHours
import NR15.Root.MdFrame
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
variable {stub : TagBase F} {mask : Mem Bool} {M₀ M₁ : ℕ}


def dossier (n : ℕ) (z z' : Shelf F) (book : Binder F) (stub : TagBase F)
    (mask : Mem Bool) : Folio F :=
  (((z.old,z'.old),Binder.desk book z.owner z.board),(z.board.2.1,z'.board.2.1),
    (z.fee,z'.fee),(mask,z.cut),hours n stub z.fee z.owner)

theorem Stowed.wide (v : Stowed g N H a b M) : Reduce.Peel.Wide n g.chart := by
  intro i l
  exact v.strong.wide v.ok.tape i (Nat.zero_le _) (by rw [zero_add,← v.ok.length];exact l)

theorem Stowed.addresses (v : Stowed g N H a b M) : 
    ∀ i : Fin n, g.z.owner i.val = (g.root i).val := v.ok.names

theorem Stowed.names (v : Stowed g N H a b M) :
    ∀ i ∈ g.shape.hidden, g.z.owner i.val = (g.owner i).val := by
  intro i l
  rw [v.ok.names,Refill.same_hidden v.ok.labels l]

local notation "x₀" => dossier n g.z f.z log stub mask

theorem Stowed.closing (v : Stowed g N H a b M)
    (st : P₀.now g.shape g.owner g.fees (signs g.bits) log j₀ D) :
    Ledger.Closing (x₀).desk emb P₀.base D j₀ g.bits g.medium :=
  Parent.closeLog st v.names v.ok.values rfl

theorem Stowed.rules (v : Stowed g N H a b M) (w : Part.Ready f N H a b M₀)
    (st : P₀.now g.shape g.owner g.fees (signs g.bits) log j₀ D)
    (u : Sectors P₀.base P₀.pieces base f.chart)
    (col : P₀.base.side = signs f.bits) (prices : f.fees = P₀.fees)
    (p : ∀ i : Fin n, mask i.val = true ↔ i ∈ Δ) :
    InputRules (x₀).notice (x₀).orders (x₀).lit (x₀).cold emb
      P₀.base P₀.base.axis (skeleton P₀.pieces) base (x₀).upper (x₀).tape Δ
      g.shape D g.owner g.fees g.medium j₀ g.bits P₀.fees := by
  have h := Stowed.ready w
  have h₁ := v.closing (stub:=stub) (mask:=mask) (f:=f) st
  refine Folio.amended (b₂:=x₀) (sections (x:=x₀) (Δ:=Δ) u h₁ ?_
    v.bound.sound.width h.bound.sound.width p v.wide h.wide v.cpt h.cpt
    (col.trans h.fee) ?_ ?_ v.ok.length) h₁ p ?_ v.ok.virtual (fun i _ => v.ok.fees i)
  · intro i l
    exact ⟨_,h.bound.tape.addr i l,h.bound.tape.pivot i l⟩
  · change Synced _ _ _ _ _ _ (palette n g.lit)
    rw [← v.fee]
    exact st.2.1
  · exact ⟨_,_,_,_,_,_,_,v.ok.tape⟩
  intro i
  rw [← prices]
  exact h.ok.fees i

theorem Stowed.times (v : Stowed g N H a b M)
    (st : P₀.now g.shape g.owner g.fees (signs g.bits) log j₀ D)
    (s : stub.Encodes P₀.base) :
    ∀ l d, g.shape.Site l d → ∀ i, P₀.base.axis i ∈ d.zone →
      restoredTime (x₀).notice P₀.base.axis i = l := by
  intro l d e i hi
  have q := v.ok.tape.clean.build
  exact time_at s st.2.1 q.separate v.ok.fees v.names e hi (e.positive q)

end NR15.Root.Cargo
