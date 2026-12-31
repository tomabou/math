import NR53.LapwingThawLimit
import NR53.LapwingThawSource

/-! Run the deterministic block routine against the reconstructed slots and the temporary book. -/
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

set_option maxHeartbeats 1200000 in
theorem paid_mask_local
    (h : ∀ i, Admit (xx i) solver c₁ (η₀ i) (NN i) δ)
    (f : ∀ i, OpenBook (xx i) (slots i) (η₀ i) (NN i) δ (T₀ i))
    (pos : 0 < δ) (cap : δ ≤ 1/2) (aa : I → Addr) :
    let a := fun i => (((xx i).blank,slots i),aa i)
    Paid F (fun i => ((a i,Slim.indexed (slots i)),Rescan.Period.Stock.oldBook (slots i)))
      (fun i => tagMask solver (xx i) (aa i)) T₀ := by
  intro a
  let x := fun i => ((a i,Slim.indexed (slots i)),Rescan.Period.Stock.oldBook (slots i))
  have b : Budget T₀ := fun i => (f i).budget
  have p := Paid.input (F:=F) (a:=x) (T:=T₀)
  have v := (p.fst.fst.fst.pair p.snd).seq (paid_restore (xx:=xx) (slots:=slots)
    (fun i => (f i).book) (fun i => (f i).pays) b (fun i => (f i).axes))
  have u := paid_tagMask pos cap aa (fun i => (h i).replaced (f i))
  refine ((v.pair p.fst.fst.snd).seq (u.mono (fun i => (f i).entry))).congr ?_
  intro i
  rw [tagMask,(f i).task]
  rfl

/-! Pay for every access to the temporary book and copy the resulting tag mask. -/
theorem paced_mask_local
    (h : ∀ i, Admit (xx i) solver c₁ (η₀ i) (NN i) δ)
    (f : ∀ i, OpenBook (xx i) (slots i) (η₀ i) (NN i) δ (T₀ i))
    (pos : 0 < δ) (cap : δ ≤ 1/2) (aa : I → Addr) (Q₀ : I → ℕ) :
    Paced F (fun i => (((xx i).blank,slots i),aa i))
      (fun i => tagMask solver (xx i) (aa i))
      (fun i => T₀ i * (1+Slim.tariff (slots i).1)) Q₀ := by
  let a := fun i => (((xx i).blank,slots i),aa i)
  have p := Paid.input (F:=F) (a:=a) (T:=T₀)
  refine (Slim.with_book (.vec (.bit false)) a slots (fun i => (f i).book)
    (fun i => (f i).pays) (fun i => (f i).size) p.fst.snd p.fst.fst.fst.snd.snd.fst
    (paid_mask_local h f pos cap aa) Q₀).congr ?_
  intro i
  exact mask_preserved _ _ _

/-! Once the tag mask has been computed, the matrix operations no longer depend on the saved stack. -/
set_option maxHeartbeats 1800000 in
theorem Permit.without_stack
    (a : Permit n r₁ η N x₀ tab₀ board₀ d₂ bits δ) :
    Permit n r₁ η N x₀ tab₀ board₀ d₂.blank bits δ := by
  have h := a.charges
  have f := h.front
  have p := a.final
  exact ⟨⟨h.ticket,⟨f.one,f.out,f.first,f.print,f.flank,f.all,f.matrix,f.last⟩,
     h.hand,h.print⟩,⟨p.positive,p.length,p.width,p.dim,p.rank,p.paid,p.trim⟩⟩

theorem paid_rescue_blank
    (b : ∀ i, Authorized (np i) (rp i) (η₀ i) (NN i) (oldX i) (tables₀ i)
      (boards₀ i) (xx i) (aa i) solver c₁ δ) (pos : 0 < δ) (cap : δ ≤ 1/2) :
    Paid F (fun i => (((Uncut.thin (oldX i),tables₀ i,boards₀ i),(xx i).blank),
      tagMask solver (xx i) (aa i)))
      (fun i => (recoverBoards solver (np i) (rp i) (oldX i) (tables₀ i)
        (boards₀ i) (xx i) (aa i)).2.2)
      (fun i => entryFee δ (η₀ i) (NN i) 15) := by
  exact paid_rescued pos cap (fun i => (b i).last.without_stack)

/-! Postprocessing uses only the initial arrays, the compressed log and the saved slot indices. -/
set_option maxHeartbeats 1000000 in
theorem paced_rescue
    (b : ∀ i, Authorized (np i) (rp i) (η₀ i) (NN i) (oldX i) (tables₀ i)
      (boards₀ i) (xx i) (aa i) solver c₁ δ)
    (f : ∀ i, OpenBook (xx i) (slots i) (η₀ i) (NN i) δ (T₀ i))
    (pos : 0 < δ) (cap : δ ≤ 1/2) (Q₀ : I → ℕ) :
    Paced F (fun i => (((Uncut.thin (oldX i),tables₀ i,boards₀ i),(xx i).blank),slots i,aa i))
      (fun i => (recoverBoards solver (np i) (rp i) (oldX i) (tables₀ i)
        (boards₀ i) (xx i) (aa i)).2)
      (fun i => T₀ i * (1+Slim.tariff (slots i).1)) Q₀ := by
  let x := fun i => (((Uncut.thin (oldX i),tables₀ i,boards₀ i),(xx i).blank),slots i,aa i)
  let T := fun i => T₀ i * (1+(Slim.tariff (slots i).1:ℝ))
  have p := Paced.input (F:=F) (a:=x) (T:=T) (Q:=Q₀)
  have m := ((p.fst.snd.pair p.snd.fst).pair p.snd.snd).seq
    (paced_mask_local (fun i => (b i).first) f pos cap aa Q₀)
  have q := paid_rescue_blank b pos cap
  have le : ∀ i, entryFee δ (η₀ i) (NN i) 15 ≤ T i :=
    fun i => (f i).entry.trans
      (le_mul_of_one_le_right (zero_le_one.trans (f i).budget) (by simp))
  exact m.pair ((p.fst.pair m).thenPaid (q.mono le))

end NR53.Wedge.Spin.Deferred.Ledger
