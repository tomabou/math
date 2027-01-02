import NR53.Menu
import UMP.Dictionary

/-! Identify an arbitrary current chart with the completed basis used
in the ordinary HI search. Only the matrix already stored at the entry
is needed. This identification never selects an extra basis. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.HI
open Finset Matrix
variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {a : Roster}

theorem augmented_eq (A : Mat F r p) (J : Selection p) (S : Selection r) :
    augmented A J S = UMP.Augment.augmentedColumns A J S := by
  funext j
  cases j with
  | inl => rfl
  | inr => simp [augmented,UMP.Augment.augmentedColumns]

theorem completed : Completed A J S ↔ UMP.Augment.Completed A J S := by
  rw [Completed,augmented_eq]
  rfl

theorem independent : Free A J ↔ UMP.Independent A J := free_iff

theorem base_eq (A : Mat F r p) (e : LocalAxes J S ≃ Fin r) :
    base A e = UMP.Dictionary.baseMatrix A e.symm := by
  ext i j
  change (ground A ∘ ids J S) (e.symm j) i =
    UMP.Augment.augmentedColumns A J S (e.symm j) i
  rw [← ground_ids,augmented_eq]

theorem coordinate [DecidableEq F] (x : Input F) {J : Selection x.pairs}
    {S : Selection x.rows} (o : Order J S a) (h : Completed x.matrix J S)
    (i : LocalAxes J S) (j : Fin x.pairs) (b : Bool) :
    coords x a (o.basisOrder i).val (2*j.val+leg b) =
      UMP.Dictionary.fundamental (completed.mp h) i (j,b) := by
  rw [coords_spec x o h,chart,base_eq,← UMP.Dictionary.inverse_formula (completed.mp h)]
  simp only [submatrix_apply,Equiv.symm_apply_apply,id_eq]

theorem gain (h : Completed A J S) (w : Augment A J S K T) :
    UMP.Gain A J K := ⟨independent.mp w.1.free,w.gain h⟩

theorem shortest (h : Completed A J S) (g : UMP.Shortest A J K)
    (k : UMP.Augment.Completed A K T) (sub : T ⊆ S) :
    Augment A J S K T ∧ Lower A J S (distance J K) ∧ distance J K + 1 ≤ r := by
  refine ⟨⟨completed.mpr k,sub,?_⟩,fun _ _ w => g.2 _ (gain h w),
    UMP.Gain.le_rank (independent.mp h.free) g.1⟩
  rw [card_sdiff_of_subset sub]
  have := h.2
  have := k.2
  have := g.1.2
  omega

theorem no_more (h : Completed A J S) (m : UMP.Optimal A J) (d : ℕ) :
    Lower A J S d := by
  intro K T w
  exact ((UMP.optimal_iff_no_gain m.1).mp m ⟨K,gain h w⟩).elim

/-! Indexing the stored chart by the original pair and singleton names.
The three inverse lists are built once. -/
section

def row (a : Roster) (l : MapBack) : LocalAxes J S → ℕ
  | .inl (i,b) => 2*l.1 i.val.val + leg b
  | .inr i => 2*a.1.1+l.2.1 i.val.val

theorem row_eq (o : Order J S a) (i : LocalAxes J S) :
    row a (backIds a) i = (o.basisOrder i).val := by
  cases i with
  | inl i =>
    rw [row,backIds]
    dsimp only
    rw [invIds_at o.pairs o.atPair]
    rfl
  | inr i =>
    rw [row,backIds]
    dsimp only
    rw [invIds_at o.units o.atUnit]
    rfl

def table (J : Selection p) (S : Selection r) (a : Roster) (C : Grid F) :
    Matrix (LocalAxes J S) (Fin p × Bool) F :=
  Matrix.of fun i j => C (row a (backIds a) i) (2*j.1.val + leg j.2)

def initial [DecidableEq F] (x : State F) :=
  table (x.1.decode x.2.1) (singles x) (roster x) (coords x.1 (roster x))

theorem initial_eq [DecidableEq F] {x : State F} (h : Valid x) :
    initial x = UMP.Dictionary.fundamental (completed.mp h) := by
  obtain ⟨o⟩ := h.order
  ext i j
  rw [initial,table,Matrix.of_apply,row_eq o]
  exact coordinate _ o h _ _ _

def bits (J : Selection p) : Mem Bool :=
  fun i => if h : i < p then decide ((⟨i,h⟩ : Fin p) ∈ J) else false

def output (K : Selection p) (T : Selection r) : Answer := (bits K,bits T)

omit [Field F] in
theorem output_ok (x : Input F) (K : Selection x.pairs) (T : Selection x.rows) :
    x.decode (output K T).1 = K ∧ singles (x,output K T) = T := by
  constructor <;> ext i <;> simp [Input.decode,singles,output,bits]

end

end NR53.Ordinary.HI
