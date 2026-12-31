import Rank2.Large.Benefit

/-! All independence claims are indexed by a fixed square of consecutive colour counts. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.Large.Batch
open Matrix Finset Module Run Code Scheme Polynomial Transfer Pencil

variable {d m n p r G b h : ℕ} {I J K : Type} [Field K] [DecidableEq K]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {R Z : ℕ[X]} {g : Gauge K} {z : Fin d → K} {t : Fin m → K}
  {D : Instance m I J K} {S W : Finset (Fin m)}
  {L : Matrix I (Line m) K} {u : Resources d m r G R Z} {a : Named m r}
  {v₀ : Data n p m K} {s : Support m} {P : Matrix (Fin p) (Fin n) K}


open Assemble
abbrev Stamp (r : ℕ) := Fin (colours (r^8))
abbrev Badge (r : ℕ) := Bool × Stamp r × Stamp r
abbrev Checks (r : ℕ) := Fin 3 ⊕ Badge r

theorem checks_size (hr : 2000 ≤ r) :
    width (Fintype.card (Checks r)) ≤ r^33 := by
  have hc := Budget.count hr
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,Fintype.card_prod,
      Fintype.card_fin]
  have h₁ : 1 ≤ r := le_trans (by decide) hr
  have h := (Mono.const r 1).sum ((Mono.const r 3).sum ((hc.mul hc).scale 2) h₁) h₁
  exact h.shift ((by decide : 36 ≤ 2000).trans hr)

def Named.claim (a : Named m r) (k : Badge r) : Finset (Line m) :=
  if k.1 then
    if hi : k.2.1.val < a.data.c+1 then
      if hj : k.2.2.val < a.data.c+1 then
        a.data.arrangement ⟨_,hi⟩ ⟨_,hj⟩
      else ∅
    else ∅
  else
    if hij : k.2.2.val < k.2.1.val then bundle a.data.table k.2.1.val ⟨_,hij⟩
    else ∅

omit [DecidableEq K] [DecidableEq I] in
theorem Named.Valid.claim (ha : a.Valid L S) (k : Badge r) :
    (cols L).Good (a.claim k) := by
  unfold Named.claim
  split
  · split
    · split
      · exact (ha.data.parts.combine _).1.good _
      · exact Ground.empty_good _
    · exact Ground.empty_good _
  · split
    · exact (ha.data.complete _ k.2.1.isLt).feasible.good _
    · exact Ground.empty_good _

omit [DecidableEq K] [DecidableEq I] in
theorem Named.Valid.tables {X : Ground (Line m)} (ha : a.Valid L S)
    (h : ∀ k, X.Good (a.claim k)) (i : ℕ) (hi : i < colours (r^8)) :
    Pack X (coords S) (bundle a.data.table i) := by
  have hp := (ha.data.complete i hi).feasible
  refine ⟨hp.sub,hp.dis,fun j => ?_⟩
  have ht := h (false,⟨_,hi⟩,⟨_,j.isLt.trans hi⟩)
  simpa [Named.claim,j.isLt] using ht

omit [DecidableEq K] [DecidableEq I] in
theorem Named.Valid.groups {X : Ground (Line m)} (ha : a.Valid L S)
    (h : ∀ k, X.Good (a.claim k)) (i : Fin (a.data.c+1)) :
    Pack X (coords S) (a.data.arrangement i) := by
  have hp := (ha.data.parts.combine i).1
  refine ⟨hp.sub,hp.dis,fun j => ?_⟩
  have ht := h (true,⟨_,i.isLt.trans ha.data.count⟩,⟨_,j.isLt.trans ha.data.count⟩)
  simpa [Named.claim,i.isLt,j.isLt] using ht

omit [DecidableEq K] [DecidableEq I] [DecidableEq J] [Fintype J] in
theorem claim_moved {F : Finset (Line m)} {x : Fin m → K} {E : Matrix F I K}
    (he : E * pick D.L F = 1) (hd : regular D.C (scales x))
    (hy : regular (corrected D.C D.L F E) (scales x)) :
    (cols (transported D x)).Good F := by
  have hl : pick (transported D x) F = pick D.L F + D.L * D.movement x * pick D.C F := by
    rw [← pick_mul]
    rfl
  have h := travel_left he (of_regular hd) (of_regular hy)
  unfold Ground.Good
  rw [cols_r]
  apply le_antisymm
  · exact (rank_le_card_width _).trans (Fintype.card_coe _).le
  · change F.card ≤ (pick (transported D x) F).rank
    rw [hl]
    apply le_trans _ (rank_mul_le_right (carried E D.L (res (corrected D.C D.L F E) (scales x)) (pick D.C F)) _)
    erw [h,Matrix.rank_one,Fintype.card_coe]

end Rank2.Large.Batch
