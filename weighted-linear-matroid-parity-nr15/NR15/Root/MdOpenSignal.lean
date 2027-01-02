import NR15.Marks.Fees
import NR15.Marks.Panel
import NR15.Marks.Truth
import NR53.FlipLast
import NR15.Root.MdFolioOffer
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

open NR15.Root.Solo.Relaunch NR53.Repair.Actual.Middle.Veil.Prefixes
variable {X : Selection p} {v : Branched.Addr} {x₀ y₀ mask : Mem Bool}
    {z : Part F n} {D₀ : Postorder.Split.Table} {p₀ : Mem ℕ}
    {grid : Grid F} {side₀ : EntryData F} {ν μ : Fin n → Prop}
    {L₀ L₁ : ℕ}

def selectedPairs (n p : ℕ) (v : Branched.Addr) (x y : Mem Bool) : Branched.Switch :=
  ((p,0,n),v,(x,x),y,y)

def widened (n p : ℕ) (v : Branched.Addr) (x y mask : Mem Bool) :=
  tab false n (fun i => Branched.bits (selectedPairs n p v x y) i || mask i)

theorem selectedPairs_exact {leg : Branched.Layout p S n}
    (c : Branched.Names leg v) (hx : oldMark p x₀ = X) (hy : oldMark p y₀ = J)
    (i : Fin n) :
    Branched.bits (selectedPairs n p v x₀ y₀) i.val = true ↔ i ∈ NR15.Marks.axes leg X J := by
  have d (j : Fin p) : Branched.diff p (x₀,x₀) (y₀,y₀) j.val = true ↔ j ∈ X ∆ J := by
    rw [Branched.diff,tab_in _ _ j.isLt,← hx,← hy,Finset.mem_symmDiff]
    simp only [NR15.Marks.mem]
    cases x₀ j.val <;> cases y₀ j.val <;> decide
  simp only [selectedPairs,Branched.bits,Branched.united,tab_in _ _ i.isLt,Bool.or_eq_true,
    scatter_spec]
  constructor
  · rintro ((⟨j,t,e,y⟩|⟨j,t,e,y⟩)|⟨j,t,e,y⟩)
    · exact ⟨⟨j,t⟩,(d _).mp e,false,Fin.ext ((c.tip ⟨j,t⟩).symm.trans y)⟩
    · rw [Branched.addr2,tab_in _ _ t] at y
      exact ⟨⟨j,t⟩,(d _).mp e,true,Fin.ext ((c.other ⟨j,t⟩).symm.trans y)⟩
    omega
  · rintro ⟨j,t,(_|_),rfl⟩
    · exact .inl (.inl ⟨_,j.isLt,(d _).mpr t,c.tip j⟩)
    exact .inl (.inr ⟨_,j.isLt,(d _).mpr t,by
      rw [Branched.addr2,tab_in _ _ j.isLt,c.other j]⟩)

theorem widened_exact {leg : Branched.Layout p S n}
    (c : Branched.Names leg v) (hx : oldMark p x₀ = X) (hy : oldMark p y₀ = J)
    (r₀ : ∀ i : Fin n, mask i.val = true ↔ ν i) (i : Fin n) :
    widened n p v x₀ y₀ mask i.val = true ↔ i ∈ NR15.Marks.axes leg X J ∨ ν i := by
  rw [widened,tab_in _ _ i.isLt,Bool.or_eq_true,selectedPairs_exact c hx hy,r₀]

theorem Offer.more {mask₁ : Mem Bool}
    (y : Offer task side₀ N H a b m L₀ z grid D₀ p₀ mask ν)
    (h : ∀ i, ν i → μ i)
    (u : ∀ i : Fin n, mask₁ i.val = true ↔ μ i)
    (g : Tidy.LowInvoice n z.chart μ L₁ N H a z.lit) :
    Offer task side₀ N H a b m L₁ z grid D₀ p₀ mask₁ μ := by
  have sub : Matching.chosen n N H a z.chart z.lit μ ⊆
      Matching.chosen n N H a z.chart z.lit ν := by
    intro i q
    refine ⟨q.1,q.2.1,?_⟩
    rintro ⟨j,l,p⟩
    exact q.2.2 ⟨j,l,h j p⟩
  exact ⟨y.ok,y.travel,y.short,y.lined,y.access,y.count,u,g,
    fun k q => y.stable k (sub q),fun k q => y.earlier k (sub q)⟩

theorem Offer.widen
    (y : Offer task side₀ N H a b m L₀ z grid D₀ p₀ mask ν)
    (hx : oldMark p x₀ = X) (hy : oldMark p y₀ = J)
    (g : Tidy.LowInvoice n z.chart (fun i => i ∈ NR15.Marks.axes (Branched.layout task) X J ∨ ν i)
      L₁ N H a z.lit) :
    Offer task side₀ N H a b m L₁ z grid D₀ p₀ (widened n p side₀.1 x₀ y₀ mask)
      (fun i => i ∈ NR15.Marks.axes (Branched.layout task) X J ∨ ν i) :=
  y.more (fun _ => Or.inr) (widened_exact y.access.names hx hy y.tracked) g


theorem pay_widened {A₁ : Type} {inp : ι → A₁} {p₁ n₁ : ι → ℕ}
    {v₁ : ι → Branched.Addr} {x₁ y₁ m₁ : ι → Mem Bool}
    (b : Budget T) (n : Paid F inp n₁ T) (w : ∀ i, (n₁ i:ℝ) ≤ T i)
    (a : Paid F inp p₁ T) (u : ∀ i, (p₁ i:ℝ) ≤ T i)
    (v : Paid F inp v₁ T) (x : Paid F inp x₁ T) (y : Paid F inp y₁ T)
    (m : Paid F inp m₁ T) :
    Paid F inp (fun i => widened (n₁ i) (p₁ i) (v₁ i) (x₁ i) (y₁ i) (m₁ i)) T := by
  have h : Paid F inp (fun i => selectedPairs (n₁ i) (p₁ i) (v₁ i) (x₁ i) (y₁ i)) T :=
    (a.pair (((Fixed.num 0).paid inp b).pair n)).pair (v.pair ((x.pair x).pair (y.pair y)))
  have l := h.seq (Branched.paid_bits F _ b u (fun i => by change ((0:ℕ):ℝ) ≤ _;rw [Nat.cast_zero];exact zero_le_one.trans (b i)) w)
  let e := Fixed.var (F:=F) (X:=(ℕ × Mem Bool × Mem Bool) × ℕ)
  exact (n.pair (l.pair m)).seq (Fixed.left.payTab (Fixed.bit false)
    ((e.fst.snd.fst.get e.snd).either (e.fst.snd.snd.get e.snd)) _ b w)

end NR15.Root.Cargo
