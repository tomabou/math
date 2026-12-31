import Rank2.Large.Order
import Rank2.Large.Offer

/-! Residuals of thin linear combinations. Each referenced column
entry is obtained by a delayed-table probe including all pending
rank-one factors. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Residual
open Matrix Run Code Cache
variable {E I L K : Type} [Field K] [DecidableEq K] [Fintype E] [Online.Address E] [Fintype I] [Online.Address I] [Fintype L] [Online.Address L]
  [DecidableEq E] {s b N t H : ℕ} {g : Gauge K} {A : Matrix E I K} {J M : Finset E}
  {V : Submodule K (E → K)} {P : Matrix E E K}
  {m : MM.Product E I (Fin s)} {T : Cache.Data E I K s}

abbrev Source (E I L : Type) (s : ℕ) := Both (Tape E I s) (Table L Scalar)

def combination (A : Matrix E I K) (f : L → I) (w : L → K) :=
  A.submatrix id f *ᵥ w

omit [DecidableEq K] [DecidableEq E] [Fintype I] [Online.Address E] [Online.Address I] [Online.Address L] in
theorem combination_left (P : Matrix E E K) (A : Matrix E I K) (f : L → I) (w : L → K) :
    P *ᵥ combination A f w = combination (P*A) f w := by
  rw [combination,Matrix.mulVec_mulVec,combination,
    Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,Matrix.submatrix_id_id]

def term (f : L → I) (i : E) (j : L) : Code (Source E I L s) Scalar :=
  .mul (.seq .fst (entry s i (f j))) (.atIdx .snd j)

def sparse (f : L → I) : Code (Source E I L s) (Packet E I s) :=
  .pair .fst (.tab fun i => Code.fixedSum (term f i))

def probeH (N b : ℕ) := vol N (scalarH N b) + readH N (storeH N b)
def sparseH (N b : ℕ) := probeH N b + vol N b + N + 2
def sparseW (N s d : ℕ) := N * ((readCost s + 4)*d + 3)

omit [Online.Address E] [Online.Address I] in
theorem sparse_spec (hl : Limits m g A N b t H) (hf : Holds g N b A P J V T)
    (hs : Fintype.card L ≤ N) (f : L → I) {w : L → K} (hw : ∀ j, height g (w j) ≤ b) :
    Meets ((sparse f).run (height g) (T.tape,w)) (T.tape,P *ᵥ combination A f w)
      (sparseW N s (Fintype.card L)) (sparseH N b) := by
  have hv : Small g (scalarH N b) T.total := by
    rw [hf.table]
    exact table_small hl hf.chart hf.span
  obtain ⟨d,hd⟩ := hv.panel hl.rows hl.cols
  have hd' := hd.mono (show vol N (scalarH N b) ≤ probeH N b from Nat.le_add_right ..)
  let W : Matrix L Unit K := Matrix.of fun i _ => w i
  have hw' : Small g b W := fun i _ => hw i
  obtain ⟨e,he⟩ := hw'.panel hs
    (show Fintype.card Unit ≤ N by simp; exact hl.pos.trans_le hl.chunk)
  have hr : Meets ((Code.fst : Code (Source E I L s) _).run (height g) (T.tape,w))
      T.tape 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hu : Meets ((Code.snd : Code (Source E I L s) _).run (height g) (T.tape,w))
      w 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have ht (i : E) (j : L) :
      Computes g (term f i j) (T.tape,w) (T.total i (f j) * w j)
        (readCost s + 3) (d*e) (probeH N b + vol N b) := by
    have hq := seq_meets hr (entry_meets hf.good hl.rows hl.cols hl.chunk i (f j))
    have h₁ : Computes g (.seq .fst (entry s i (f j)) : Code (Source E I L s) Scalar)
        (T.tape,w) (T.total i (f j)) (readCost s) d (probeH N b) :=
      ⟨hq.weaken (by omega) (by unfold probeH; omega),hd'.entry _ _⟩
    have h₂ : Computes g (.atIdx .snd j : Code (Source E I L s) Scalar)
        (T.tape,w) (w j) 2 e (vol N b) :=
      ⟨(atIdx_meets _ hu).weaken le_rfl (Nat.zero_le _),he.entry _ ()⟩
    exact h₁.mul h₂
  have hb : ValidScale g (probeH N b + vol N b) (d*e) := hd'.bound.mul he.bound
  have hsum := Code.tab_meets (fun i => (fixedSum_computes
    (mul_ne_zero hd'.pos he.pos) hb (ht i)).1)
  rw [combination_left,← hf.table]
  refine (pair_meets hr hsum).weaken ?_ ?_
  · rw [Nat.zero_add]
    exact Nat.mul_le_mul_right _ hl.rows
  · unfold sparseH; omega

def addSparse (m : MM.Product E I (Fin s)) (J M : Finset E) (f : L → I) :
    Flow (Source E I L s) (Tape E I s) (Option E) :=
  (Flow.exec (sparse f) ()).bind fun _ => offer m J M

omit [Online.Address I] in
theorem addSparse_spec (hl : Limits m g A N b t H) (hf : Holds g N b A P J V T)
    (hs : Fintype.card L ≤ N) (f : L → I) {w : L → K} (hw : ∀ j, height g (w j) ≤ b)
    (hx : ∀ i, height g (combination A f w i) ≤ b)
    (hm : Seen M (V ⊔ K ∙ combination A f w)) :
    ∃ r T', Holds g N b A (action P (combination A f w) r)
        (gain J r) (V ⊔ K ∙ combination A f w) T' ∧
      (r = none ↔ combination A f w ∈ V) ∧ (∀ j, r = some j → j ∈ M ∧ j ∉ J) ∧
      Flow.Holds (addSparse m J M f) (height g) (T.tape,w) T'.tape r
        (sparseW N s (Fintype.card L) + (cost N s + bill s N t J.card (gain J r).card))
        (max (sparseH N b) (peak N H b)) := by
  obtain ⟨r,T',hT,hr,hj,hu⟩ := offer_spec hl hf hx hm
  exact ⟨r,T',hT,hr,hj,Flow.Holds.bind (Flow.exec_spec (sparse_spec hl hf hs f hw) ()) hu⟩

end Rank2.Large.Residual
