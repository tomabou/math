import Rank2.Prime.ParityModel
import Rank2.Prime.ParityVerified
import Rank2.Prime.ExponentPeak

/-! End-to-end cost from the column matrix alone. Along with the masks, emit
the exponent vector as an actual integer array. Empty dimensions incur only
mask-writing costs, with no field operations. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Parity
open Matrix Code Run Pencil Primal Polynomial

variable {n m : ℕ} {K : Type} [Field K] {U : Matrix (Fin n) (Line m) K}
    {s : Support m} {y : Primal.Report n n m} {g : Gauge K} {b w : ℕ}
    {P Q : ℕ[X]} {q : Solver n m}

abbrev Result (n m : ℕ) := Both (Record n n m) (Table (Fin m) Index)
abbrev Routine (n m : ℕ) := Code (Input n m) (Result n m)

def encodeDirect (q : Solver n m) : Routine n m :=
  ((encode n m).seq q).seq (.pair .arg (.tab fun i =>
    .cond (.atIdx (.seq .snd .fst) i) (.number 2) (.number 0)))

def blankDirect (n m : ℕ) : Routine n m :=
  .pair (.pair (.number 0) (.pair (.tab fun _ => .flag false)
    (.pair (.tab fun _ => .flag false) (.tab fun _ => .flag false)))) (.tab fun _ => .number 0)

def GivesPairs (q : Routine n m) (w : ℕ) (P : ℕ[X]) : Prop :=
  (∀ (K : Type) [Field K] [DecidableEq K] (U : Matrix (Fin n) (Line m) K),
    let h := q.run (fun _ => 0) U
    Matching U h.val.1 ∧ h.val.2 = digits h.val.1.2.1 ∧ h.work ≤ w) ∧
  (∀ U : Matrix (Fin n) (Line m) ℚ,
    let h := q.run bits U
    Matching U h.val.1 ∧ h.val.2 = digits h.val.1.2.1 ∧ h.work ≤ w ∧ h.peak ≤ P.eval (entries U))

def directW (n m w : ℕ) := encodeW n m + w + 6*m + 6*n + 1

theorem direct_ok [DecidableEq K] (hu : Small g b U)
    (hc : Completed (model U) (q.run (height g) (model U)).val)
    (hw : (q.run (height g) (model U)).work ≤ w) :
    let h := (encodeDirect q).run (height g) U
    Matching U h.val.1 ∧ h.val.2 = digits h.val.1.2.1 ∧ h.work ≤ directW n m w ∧
      h.peak ≤ b+5+(q.run (height g) (model U)).peak := by
  let v := q.run (height g) (model U)
  have hy : Meets v v.val w v.peak := ⟨rfl,hw,le_rfl⟩
  have ha : Meets ((.arg : Code (Record n n m) _).run (height g) v.val) v.val 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have he (i : Fin m) : Meets ((.cond (.atIdx (.seq .snd .fst) i) (.number 2) (.number 0) :
      Code (Record n n m) Index).run (height g) v.val) (digits v.val.2.1 i) 4 0 := by
    cases h : v.val.2.1 i <;> simp [digits,Meets,Code.run,Run.step,Run.pure,Run.bind,atIdx,h]
  have hm := Code.seq_meets (Code.seq_meets (encode_ok hu).1 hy)
    (Code.pair_meets ha (Code.tab_meets he))
  dsimp only
  rw [encodeDirect,hm.1]
  refine ⟨(hc.success (model_form U)).matching,rfl,hm.2.1.trans ?_,hm.2.2.trans ?_⟩
  · rw [Fintype.card_fin]
    unfold directW
    omega
  · change _ ≤ b+5+v.peak
    omega

theorem blank_ok_direct [DecidableEq K] (g : Gauge K) (U : Matrix (Fin n) (Line m) K) :
    Meets ((blankDirect n m).run (height g) U)
      (emptyReport n n m, digits (fun _ => false)) (directW n m w) 0 := by
  have hl : Meets ((.number 0 : Code (Input n m) Index).run (height g) U) 0 1 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hf : Meets ((.flag false : Code (Input n m) Flag).run (height g) U) false 1 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have ht (r : ℕ) := Code.tab_meets fun _ : Fin r => hf
  exact (pair_meets (pair_meets hl (pair_meets (ht m) (pair_meets (ht n) (ht n))))
    (Code.tab_meets fun _ : Fin m => hl)).weaken
      (by simp only [Fintype.card_fin,directW];omega) le_rfl

theorem blank_pairs (he : n = 0 ∨ m = 0) (P : ℕ[X]) (w : ℕ) :
    GivesPairs (blankDirect n m) (directW n m w) P := by
  constructor
  · intro K _ _ U
    have h := blank_ok_direct (w:=w) none U
    dsimp only
    rw [← height_plain,h.1]
    exact ⟨empty_matching he U,rfl,h.2.1⟩
  · intro U
    have h := blank_ok_direct (w:=w) rational U
    dsimp only
    rw [← height_rational,h.1]
    exact ⟨empty_matching he U,rfl,h.2.1,h.2.2.trans (Nat.zero_le _)⟩

end Rank2.Parity

