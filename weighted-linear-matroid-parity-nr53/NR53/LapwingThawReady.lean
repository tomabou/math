import NR53.LapwingThawPrice

/-! The original room bound and retained shelf supply every precondition of the scoped lookup. -/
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

theorem desk_sized (q : Admit d₂ solver c₁ η N δ) (u : 0 < δ) (t : δ ≤ 1/2) :
    (d₂.1.2.2.1:ℝ)+1 ≤ openPrice δ η N := by
  have p := q.size.trans (task_bound u t q.one q.wide)
  have s := fee_lower (N:=N) q.one u
  have l : (1:ℝ) ≤ N := Nat.one_le_cast.mpr ((pow_pos q.one _).trans_le q.wide)
  unfold openPrice
  linarith

theorem checked_book (r : Rescan.Room a₃ z₃ N)
    (b : Rescan.Renew.Feed.Shelf z₃.2 a₃.2.1.1 N sl)
    (q : Admit (atEnd r₁ m (cabinet z₃) z₃.2.2 tab₀ v y₁)
      solver c₁ a₃.2.1.1 N δ) (u : 0 < δ) (t : δ ≤ 1/2) :
    OpenBook (atEnd r₁ m (cabinet z₃) z₃.2.2 tab₀ v y₁)
      sl a₃.2.1.1 N δ (openPrice δ a₃.2.1.1 N) := by
  have acc : Branched.Window.Access (Rescan.query a₃ z₃) sl := b.access _ _ _ _
  have lo := fee_lower (N:=N) q.one u
  have c : entryFee δ a₃.2.1.1 N 15 ≤ openPrice δ a₃.2.1.1 N :=
    le_mul_of_one_le_left ((Nat.cast_nonneg _).trans lo) (by norm_num)
  refine ⟨b.fits,b.book.trans (memory_fee u q.one),?_,desk_sized q u t,c,
    Desk.restored_task acc⟩
  have size : Rescan.width z₃ = sl.1.1.1.1.width := acc.size
  have w := r.span
  exact le_trans (Nat.cast_le.mpr (by omega)) (lo.trans c)

end NR53.Wedge.Spin.Deferred.Ledger
