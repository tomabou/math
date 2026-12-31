import Rank2.Large.Order
import Rank2.Large.Resources

/-! For every block, scan both columns through the thin classes.
An extra empty class provides a harmless tag for uncovered blocks. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.Large.Batch
open Matrix Finset Module Run Code Scheme Polynomial Transfer Pencil

variable {d m n p r G b h : ℕ} {I J K : Type} [Field K] [DecidableEq K]
  [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [DecidableEq I] [DecidableEq J]
  {R Z : ℕ[X]} {g : Gauge K} {z : Fin d → K} {t : Fin m → K}
  {D : Instance m I J K} {S W : Finset (Fin m)}

open Flow
variable {c : ℕ} {T : Fin c → Finset (Line m)} {E : Wire}

abbrev PaintChoice (m c : ℕ) := Fin m → Option (Fin c × Fin 2)

def belongs (T : Fin c → Finset (Line m)) (i : Fin m)
    (u : Fin c × Fin 2) := (i,u.2) ∈ T u.1

def record (T : Fin c → Finset (Line m)) (A : PaintChoice m c) (W : Finset (Fin m)) :
    Trial.Label m (Fin (c+1)) :=
  ⟨W,⟨fun i => (i,((A i).map Prod.snd).getD 0),
    fun i => ((A i).map fun p => p.1.succ).getD 0⟩,more T⟩

structure Covers (T : Fin c → Finset (Line m)) (M : Trial.Label m (Fin (c+1))) : Prop where
  pieces : M.pieces = more T
  well : ∀ i ∈ M.S, (M.tags.tag i).1 = i
  member : ∀ i ∈ M.S, M.tags.tag i ∈ M.pieces (M.tags.colour i)
  covers : used T ⊆ coords M.S
  witnessed : ∀ i ∈ M.S, ∃ j, (i,j) ∈ used T

abbrev TagBook (m c : ℕ) := Table (Fin c) (PutMask.Map (Line m))

def present (i : Fin m) (p : Fin c × Fin 2) : Code (TagBook m c) Flag :=
  .atIdx (.atIdx .arg p.1) (i,p.2)

def usedTag (o : Option (Fin c × Fin 2)) : Code E Flag :=
  Tests.neg (Paint.eqCode (.number (Online.Numbered.serial o)) (.number (Online.Numbered.serial (none : Option (Fin c × Fin 2)))))

def tag (T : Fin c → Finset (Line m)) : Flow E E (Trial.Label m (Fin (c+1))) :=
  ((Flow.everyAll (fun i => Flow.scanAll (present i)) (fun _ => none)).runOn
    (.tab (fun j => PutMask.buildSet (T j)))).bind fun A =>
    (Flow.collectAll fun i => usedTag (A i)).map fun l => record T A l.toFinset

def tagCost (m c : ℕ) := c*(m*2*6+2) + m*(c*2*5+1) + m*12

theorem present_ok (h : K → ℕ) (T : Fin c → Finset (Line m)) (i : Fin m)
    (p : Fin c × Fin 2) :
    Tests (present i p) h (fun j => PutMask.bits (T j)) (belongs T i p) 4 0 := by
  unfold belongs
  exact ⟨_,decide_eq_true_iff,⟨rfl,le_rfl,le_rfl⟩⟩

theorem usedTag_ok (h : K → ℕ) (x : E K) (o : Option (Fin c × Fin 2)) :
    Tests (usedTag o) h x (o.isSome = true) 10 0 := by
  have hh := (Paint.eqCode_spec (Paint.number_spec h x (Online.Numbered.serial o))
    (Paint.number_spec h x (Online.Numbered.serial (none : Option (Fin c × Fin 2))))).iff (Online.Numbered.serial_eq _ _)
  exact hh.not.iff (by cases o <;> simp)

theorem record_ok {A : PaintChoice m c} (h : ∀ i, Hit (belongs T i) (A i)) :
    Covers T (record T A (univ.filter fun i => (A i).isSome = true)) := by
  refine ⟨rfl,fun _ _ => rfl,?_,?_,?_⟩
  · intro i hi
    have hh := h i
    have hh' := (mem_filter.mp hi).2
    cases he : A i with
    | none => simp [he] at hh'
    | some p =>
      rw [he,Hit] at hh
      simpa [record,he,more] using (show (i,p.2) ∈ T p.1 from hh)
  · rintro ⟨i,j⟩ hi
    obtain ⟨k,hk⟩ := mem_used.mp hi
    have hh := h i
    refine (in_coords ..).mpr (mem_filter.mpr ⟨mem_univ _,?_⟩)
    change (A i).isSome = true
    cases he : A i with
    | none =>
      rw [he,Hit] at hh
      exact (hh (k,j) hk).elim
    | some p => rfl
  · intro i hi
    have hh := h i
    have hh' := (mem_filter.mp hi).2
    cases he : A i with
    | none => simp [he] at hh'
    | some p =>
      rw [he,Hit] at hh
      exact ⟨p.2,mem_used.mpr ⟨p.1,hh⟩⟩

theorem tag_ok (T : Fin c → Finset (Line m)) (g : Gauge K) (x : E K) :
    ∃ M, Covers T M ∧ Holds (tag T) (height g) x x M (tagCost m c) 0 := by
  obtain ⟨A,hA,h₁⟩ := everyAll_spec (P := fun i o => Hit (belongs T i) o)
    (fun i => scanAll_spec (present_ok (height g) T i)) (fun _ => none)
  have ht := Code.tab_meets (fun j => PutMask.buildSet_ok (T j) (height g) x)
  rw [Fintype.card_fin,line_size] at ht
  let W := univ.filter fun i => (A i).isSome = true
  have h₂ := Flow.collectAll_spec (S := W) (fun i =>
    (usedTag_ok (height g) x (A i)).iff (by simp [W]))
  have h₃ := h₂.map (fun l => record T A l.toFinset)
  rw [orderedPart_finset,Fintype.card_fin] at h₃
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at h₁
  exact ⟨_,record_ok hA,Holds.bind (h₁.runOn ht) h₃⟩

variable {M : Trial.Label m (Fin (c+1))} {L : Matrix I (Line m) K}
  {A B Ω : Finset (Line m)} {η : ℕ}
  {H : Fin (c+2) → Finset (Line m)} {V : Fin (c+1) → Finset (Line m)}

omit [DecidableEq I] [DecidableEq K] [Online.Address I] in
theorem Covers.sub (h : Covers T M) (hp : Pieces (cols L) (coords S) A B η H V T) :
    M.S ⊆ S := by
  intro i hi
  obtain ⟨j,hj⟩ := h.witnessed i hi
  exact (in_coords S (i,j)).mp (mem_sdiff.mp (hp.dp.used_sub hj)).1

omit [DecidableEq I] [DecidableEq K] [Online.Address I] in
theorem Covers.valid (h : Covers T M) (hp : Pieces (cols L) Ω A B η H V T) :
    M.Valid L := by
  refine ⟨?_,h.member,h.well⟩
  rw [h.pieces]
  intro i
  have hh := hp.dp.more.good i
  exact le_antisymm ((cols L).size _) (hh.ge.trans ((cols L).contract_le _ _))

omit [DecidableEq K] [Online.Address I] in
theorem Covers.corrected (h : Covers T M) (hp : Pieces (cols L) Ω A B η H V T)
    {Y : Matrix (first H V) I K} (he : Y * pick L (first H V) = 1) :
    M.Valid ((1-pick L (first H V)*Y)*L) := by
  refine ⟨?_,h.member,h.well⟩
  rw [h.pieces,show cols ((1-pick L (first H V)*Y)*L) =
      (cols L).contract (first H V) from projection (Q := Y) (by
        change pick L _*Y*pick L _ = pick L _
        rw [Matrix.mul_assoc,he,Matrix.mul_one])]
  intro i
  have hh := hp.dp.more.good i
  exact le_antisymm (Ground.size ..) (hh.ge.trans ((cols L).contract_anti hp.first_le _))

end Rank2.Large.Batch
