import NR53.LapwingThawSource
import NR53.InitLabPeriodSaves
import NR53.TieLabStockAccess
import NR53.BookRunInside

/-! Read one height and one depth per axis. The resulting array supplies the actual deferred lookup. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger
open NR53.Branched NR53.Branched.UpperFile NR53.Branched.UpperFile.Wave
open Matrix Finset Skew Wedge Spin Spin.Deferred Front
variable {F : Type} [Field F] [DecidableEq F] {α : Addresses}
variable {x : Wave F}
variable {r : Bool} {root ρ ρ' : Fin x.width → Fin x.width}
  {c : Upper (Fin x.width)} {π p q : Fin x.width → ℤ} {s : Fin x.width → Bool}
  {Δ : Set (Fin x.width)} {Z W : List (Fin x.width)} {w b : ℤ}
  {P₀ P₁ : FamilyOut F (Fin x.width)}
  {A C H : Form F (Fin x.width → F)}
  {A₀ A₁ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}
  {t y : Ext F (Fin x.width → F)}
open Crop
variable {V : Type} [Fintype V] {n k : ℕ} {B : Base V n} {D : V → Act F n}
  {v : Log F} {e : Fin x.width ↪ Fin n}
  
open Phys Refill Rescan.Period Recovery.Extract
open scoped Classical symmDiff
variable [DecidableEq V] {m d h : ℕ} {S U : Selection d}
  {τ : Reprice.Task (Ordinary.Name m S) x.width}
  {sub : U ⊆ S} {z : Restart.Labels} {root' : Fin x.width → Fin x.width}
  {M : Mem (Pile F)} {D₀ : ℕ} {len : Mem ℕ}
  {o : Atlas F V n d m} {K : Mat F d m} {costs : Fin m → ℤ} {L : Prices d h}
  {J J₀ : Selection m}
  {g : Fin (z.width x.bitAt) ↪ Fin x.width}
  {τ' : Reprice.Task (Ordinary.Name m U) (z.width x.bitAt)}
  {φ : Fin (z.width x.bitAt) → Fin (z.width x.bitAt)}
  {a : Upper (Fin (z.width x.bitAt))} {Q : FamilyOut F (Fin (z.width x.bitAt))}
  {G : Ext F (Fin (z.width x.bitAt) → F) ≃ₗ[F] Ext F (Fin (z.width x.bitAt) → F)}
  {f : Fin (z.width x.bitAt) → Fin (z.width x.bitAt)}
  {T : Fin (z.width x.bitAt) → FamilyOut F (Fin (z.width x.bitAt))}
open NR53.Branched.Rescan.Period.Bound Substitute.Pool Ordinary
variable {answer : Answer} {opt : ℕ × ℕ × Bool} {rank maxH width span tick N : ℕ}
  {head : Mem ℕ} {b₀ : Addr} {lit : Mem Bool}
variable {y₁ : Reentry F}
open Phys.Reader Phys.Reader.Collect Phys.Bands.Level Packing Recovery NR53.Wedge.Spin.Deferred.Blocks
variable {x₀ : Cabinet F} {r₁ η c₁ : ℕ} {stack : IndexStack F}
  {addr : Addr} {board₀ : Flip.Board F} {C₁ : Matrix (Fin n) (Fin n) F}
  {D₁ H₁ : ℕ} {s₀ : Fin n → ℤ} {R₁ : Region} {ν : V → R₁.H} {d₀ : V → ℕ}
  {e₁ : Fin y₁.width ↪ Fin n} {X : Upper (Fin y₁.width)}
  {φ₁ : Fin y₁.width → Fin y₁.width} {q₁ : Fin y₁.width → ℤ}
  {σ₁ : Reprice.Task (Ordinary.Name m (chosen d answer.2)) y₁.width}
  {P₂ : FamilyOut F (Fin y₁.width)}
  {G₁ : Ext F (Fin y₁.width → F) ≃ₗ[F] Ext F (Fin y₁.width → F)}
  {C₂ : Form F (Fin y₁.width → F)} {δ : ℝ} {solver : Code F (Blocks.Task F) IDs}
open Circuit Elim
variable {d₂ : Desk F} {out : Returned F}
  {t₁ : Fin y₁.width → Bool} {p₁ : Fin y₁.width → ℤ}
variable {changes : Selection m} {Z₁ : List (Fin y₁.width)} {old bits : Mem Bool}
open Restitch
variable {sl : Slim.Start F} {ii : ℕ} {tab₀ : Tables}
  {z₃ : Rescan.State F} {N₀ : ℕ} {a₃ : Rescan.Settings}
open Hidden
variable {I : Type*} {T₀ : I → ℝ} {Q₀ : I → ℕ}
  {xx : I → Desk F} {slots : I → Slim.Start F}
  {aa : I → Addr} {η₀ np rp NN : I → ℕ} {oldX : I → Cabinet F}
  {tables₀ : I → Tables} {boards₀ : I → Flip.Board F}

theorem paid_cold_lookup (fit : ∀ i, Slim.Fits (slots i))
    (bill : ∀ i, Slim.bookCost (slots i).1 ≤ T₀ i) (b : Budget T₀)
    (bound : ∀ i, ((slots i).1.1.1.1.width:ℝ) ≤ T₀ i) :
    Paid F (fun i => ((xx i).blank,slots i))
      (fun i => cold (slots i) (xx i).lookup) T₀ := by
  let A := Desk F × Slim.Start F
  let a := fun i => ((xx i).blank,slots i)
  have t := Fixed.var (F:=F) (X:=A)
  have y := Fixed.var (F:=F) (X:=A × ℕ)
  have size := Slim.fix_size t.snd.fst.fst.fst.fst
  have p := (y.fst.fst.snd.snd.fst.get y.snd).snd.fst
  have v := y.fst.fst.snd.snd.snd.snd.fst.get y.snd
  have g := Fixed.payTab size (.num 0) (p.dec v) a b bound
  let x := Paid.input (F:=F) (a:=a) (T:=T₀)
  exact ((x.snd.pair g).seq ((Bound.pay_cold _ fit).mono bill)).congr
    (fun i => cold_clipped (xx i).lookup (slots i))

theorem paid_restore (fit : ∀ i, Slim.Fits (slots i))
    (bill : ∀ i, Slim.bookCost (slots i).1 ≤ T₀ i) (b : Budget T₀)
    (bound : ∀ i, ((slots i).1.1.1.1.width:ℝ) ≤ T₀ i) :
    Paid F (fun i => (((xx i).blank,slots i),Rescan.Period.Stock.oldBook (slots i)))
      (fun i => (xx i).restore (slots i)) T₀ := by
  let x := fun i => (((xx i).blank,slots i),Rescan.Period.Stock.oldBook (slots i))
  have y := Paid.input (F:=F) (a:=x) (T:=T₀)
  have u := y.fst.seq (paid_cold_lookup fit bill b bound)
  have s := u.fst.pair (u.snd.pair y.snd)
  have q := y.fst.fst.snd
  exact y.fst.fst.fst.pair (q.fst.pair (q.snd.fst.pair (s.pair q.snd.snd.snd)))

/-! A finite tag mask can cross the scope of a temporary book, including its constant tail. -/
theorem mask_preserved (x : Desk F) (solver : Code F (Blocks.Task F) IDs) (a : Addr) :
    (Scope.Seal.vec (Scope.Cell.bit (F:=F) false)).copy x.1.2.2.1 (tagMask solver x a) =
      tagMask solver x a := by
  funext j
  change (if j < x.1.2.2.1 then tagMask solver x a j else false) = _
  split
  · rfl
  next h =>
    rw [tagMask,supportAt,markTags,tab_out _ _ (le_of_not_gt h)]

structure OpenBook (d₂ : Desk F) (sl : Slim.Start F)
    (η N : ℕ) (δ price : ℝ) : Prop where
  book : Slim.Fits sl
  pays : Slim.bookCost sl.1 ≤ price
  axes : (sl.1.1.1.1.width:ℝ) ≤ price
  size : (d₂.1.2.2.1:ℝ)+1 ≤ price
  entry : entryFee δ η N 15 ≤ price
  task : (d₂.restore sl).task = d₂.task

theorem Admit.replaced (h : Admit d₂ solver c₁ η N δ)
    {cost : ℝ} (f : OpenBook d₂ sl η N δ cost) :
    Admit (d₂.restore sl) solver c₁ η N δ :=
  ⟨h.one,h.wide,h.width,h.count,h.size,h.grid,by rw [f.task]; exact h.work⟩

theorem OpenBook.budget {price : ℝ} (v : OpenBook d₂ sl η N δ price) :
    (1:ℝ) ≤ price := (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans v.size

end NR53.Wedge.Spin.Deferred.Ledger
