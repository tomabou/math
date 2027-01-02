import NR15.Flag.RTBill

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.RT
open NR15.Radius NR15.Height NR15.Tier.Track
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}

variable {α γ : Spin.Structure (Fin n)} {T' : FamilyOut F (Fin n)}
  {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' p' σ' : Fin n → ℤ} {chk : Check F (Fin n)} {Y₀ : Set (Fin n)}
  {F₀ : Form F (Fin n → F)} {G : Matrix (Fin n) (Fin n) F}


open Wedge.Spin.Fold
variable {a₀ b₀ : Slip F (Fin n)} {xs ys : List (Slip F (Fin n))}
  {S A : Finset (Fin n)} {g t h : ℤ}
open NR15.Coat

variable {Y' : Type} {u' : Route F n Y'} {m' : ℕ} {κ' : Replace.Packet F}

theorem sum_chips (q : RunsTo u color κ.1) (w : Quoted u κ.1 κ)
    (v : Reduce.Stack n κ xs) (p : i ∈ A) :
    charges i S A g t 0 xs =
      ((hits u κ.1 i S A g t).filter (fun k => ¬Tiny (u.zone k))).card := by
  rw [chips q w (le_of_eq v.1.symm) v.2 p (by intro k b e f; rw [← v.1,crown,sub_self])]
  have r : hits u κ.1 i S A g t ⊆ range κ.1 :=
    fun _ e => mem_range.mpr (hits_mem.mp e).1
  rw [← v.1, show ((hits u κ.1 i S A g t).filter (fun k => ¬Tiny (u.zone k))) =
      (range κ.1).filter (fun k => ¬Tiny (u.zone k) ∧ k ∈ hits u κ.1 i S A g t) from
    Finset.ext (fun k => by simp only [mem_filter]; exact
      ⟨fun h => ⟨r h.1,h.2,h.1⟩,fun h => ⟨h.2.2,h.2.1⟩⟩)]
  simp only [chip,← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]

theorem fewer (q : RunsTo u color κ.1) (w : Quoted u κ.1 κ)
    (r : RunsTo u' color κ'.1) (y : Quoted u' κ'.1 κ')
    (z : ∀ k < κ'.1, ¬Tiny (u'.zone k))
    (e : Reduce.Peel.Trace n κ κ') (p : i ∈ A) :
    (hits u' κ'.1 i S A g t).card ≤ (hits u κ.1 i S A g t).card := by
  obtain ⟨xs,x,l⟩ := e
  have a := sum_chips (S:=S) (g:=g) (t:=t) r y l p
  rw [filtered,filter_true_of_mem (fun k v => z k (hits_mem.mp v).1)] at a
  rw [← a]
  refine le_trans (folds q w (le_of_eq x.1.symm) x.2) ?_
  rw [sum_chips q w x p]
  exact card_filter_le _ _

theorem peel (q : RunsTo u color κ.1) (w : Quoted u κ.1 κ)
    (r : RunsTo u' color κ'.1) (y : Quoted u' κ'.1 κ')
    (z : ∀ k < κ'.1, ¬Tiny (u'.zone k))
    (e : Reduce.Peel.Trace n κ κ') (p : i ∈ A)
    (v : Bounded (targets u κ.1 i S A g) (interval u κ.1 i) h) :
    Bounded (targets u' κ'.1 i S A g) (interval u' κ'.1 i) h :=
  fun B => le_trans (sum_le_sum (fun _ _ => Int.ofNat_le.mpr (fewer q w r y z e p))) (v B)


end NR15.Flag.RT
