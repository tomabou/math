import Rank2.Large.Order
import Rank2.Large.Offer

/-! Updating a dictionary by one of the original columns. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Finset Submodule

variable {E I K : Type} [Field K] [Fintype E] [Online.Address E] [Fintype I] [Online.Address I] [DecidableEq E] [DecidableEq I]
  {S D : Finset I} {V : Submodule K (E → K)} {A : Matrix E I K}

omit [Fintype I] [Fintype E] [DecidableEq E] [Online.Address E] [Online.Address I] in
theorem space_insert (A : Matrix E I K) (x : I) (S : Finset I) :
    space A (insert x S) = space A S ⊔ K ∙ A.col x := by
  rw [show insert x S = S ∪ {x} by ext; simp,space_union]
  simp [space]

omit [Fintype I] [Fintype E] [DecidableEq E] [DecidableEq I] [Online.Address E] [Online.Address I] in
theorem col_in_space (A : Matrix E I K) {x : I} (hx : x ∈ S) :
    A.col x ∈ space A S := subset_span ⟨_,hx,rfl⟩

omit [Fintype I] [Fintype E] [DecidableEq E] [DecidableEq I] [Online.Address E] [Online.Address I] in
theorem space_le (A : Matrix E I K) (S : Finset I) (V : Submodule K (E → K)) :
    space A S ≤ V ↔ ∀ x ∈ S, A.col x ∈ V := by
  refine ⟨fun h x hx => h (col_in_space A hx),?_⟩
  intro h
  apply span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact h x hx

omit [DecidableEq E] [Online.Address E] in
theorem seen_all (V : Submodule K (E → K)) : Seen univ V :=
  fun _ _ hx => funext fun i => hx i (mem_univ i)

namespace Residual
open Run Code Cache
variable [DecidableEq K] {s b N t H : ℕ} {g : Gauge K} {J M : Finset E}
  {P : Matrix E E K} {m : MM.Product E I (Fin s)} {T : Cache.Data E I K s}

def add (m : MM.Product E I (Fin s)) (J M : Finset E) (x : I) :
    Flow (Tape E I s) (Tape E I s) (Option E) :=
  (Flow.exec (.pair .arg (.tab fun i => entry s i x)) ()).bind (fun _ => offer m J M)

def directCost (N s : ℕ) := N*(readCost s+2)+cost N s

omit [DecidableEq I] [Online.Address I] in
theorem add_spec (hl : Limits m g A N b t H) (hf : Holds g N b A P J V T)
    (x : I) (hs : Seen M (V ⊔ K ∙ A.col x)) :
    ∃ r T', Holds g N b A (action P (A.col x) r) (gain J r) (V ⊔ K ∙ A.col x) T' ∧
      (r = none ↔ A.col x ∈ V) ∧ (∀ j, r = some j → j ∈ M ∧ j ∉ J) ∧
      Flow.Holds (add m J M x) (height g) T.tape T'.tape r
        (directCost N s + bill s N t J.card (gain J r).card) (peak N H b) := by
  have ht : Meets ((Code.arg : Code (Tape E I s) _).run (height g) T.tape)
      T.tape 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hr := pair_meets ht (Code.tab_meets (fun i =>
    entry_meets hf.good hl.rows hl.cols hl.chunk i x))
  have he : (fun i => T.total i x) = P *ᵥ A.col x := by
    rw [hf.table,← col_mul_eq_mulVec_col]; rfl
  rw [he] at hr
  obtain ⟨r,T',hT,hx,hj,hw⟩ := offer_spec hl hf (x := A.col x)
    (fun i => hl.small i x) hs
  refine ⟨r,T',hT,hx,hj,
    Flow.Holds.weaken (Flow.Holds.bind (Flow.exec_spec hr ()) hw) ?_ ?_⟩
  · have := Nat.mul_le_mul_right (readCost s + 2) hl.rows
    unfold directCost; omega
  · unfold peak; omega

omit [DecidableEq I] [Online.Address E] [Online.Address I] in
theorem init_spec (hl : Limits m g A N b t H) :
    ∃ T : Cache.Data E I K s, Holds g N b A 1 ∅ ⊥ T ∧
      Meets ((Cache.init s).run (height g) A) T.tape (26*(N*N)) (peak N H b) := by
  have hc := Chart.initial K E
  have hv := Generated.zero g b E
  have ht := table_small hl hc hv
  rw [Matrix.one_mul] at ht
  have hm := init_meets g A (hl.pos.trans_le hl.chunk) hl.rows hl.cols hl.chunk
  refine ⟨Cache.Data.fresh A s,⟨hc,hv,by simp,?_⟩,hm.weaken le_rfl ?_⟩
  · exact Cache.Data.good_fresh (ht.mono (by unfold storeH; omega))
      (by unfold storeH; omega) _ _
  · unfold peak storeH; omega

end Residual
end Rank2.Large
