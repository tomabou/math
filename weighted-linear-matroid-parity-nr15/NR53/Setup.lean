import NR53.Twins
import NR53.Magnitude

/-! W.1, W.10. Glue between scalar array inputs and the doubled
minimum-cost basis. The returned mask is read only on its first p IDs. -/
set_option autoImplicit false
namespace NR53
open Finset
variable {F : Type} [Field F] [DecidableEq F] {r p : ℕ}

def priceCell (r p : ℕ) (w : Mem ℤ) (W : ℤ) (j : ℕ) :=
  ((r+1:ℕ):ℤ) * (if j < p+p then W - w (if j < p then j else j-p) else W)

def charges (r p : ℕ) (w : Mem ℤ) (W : ℤ) :=
  tab 0 (p+p+r) (priceCell r p w W)

def prepare (r p : ℕ) (X : Grid F) (w : Mem ℤ) (W : ℤ) : Input F :=
  ((r+r,p+p+r),twins r p X,charges r p w W)

def height (x : Input F) := min x.rows (2*x.pairs)
def capped (x : Input F) := compress x.rows (2*x.pairs) x.2.1
def setup (x : Input F) : Input F :=
  prepare (height x) x.pairs (capped x) x.2.2 (high x)

def BestBasis (A : Mat F r p) (w : Fin p → ℤ) (J : Selection p) :=
  CompletePairs A J ∧ ∀ K, CompletePairs A K → cost w J ≤ cost w K

def Solved (x : Input F) (a : Mem Bool) : Prop :=
  ∃ z : Fin x.pairs → Bool, BestBasis x.matrix (workCost x.weight z) (x.decode a)

omit [DecidableEq F] in
theorem charges_eq (r p : ℕ) (X : Grid F) (w : Mem ℤ) (W : ℕ) :
    (prepare r p X w W).weight ∘ number r p =
      scaled r (expense (fun i : Fin p => w i.val) W) := by
  funext j
  change charges r p w W (number r p j).val = _
  rw [charges,tab_in _ _ (number r p j).isLt]
  rcases j with (j | j) | j <;>
    simp [priceCell,number_left,number_right,number_link,expense,scaled,j.isLt]
  omega

omit [DecidableEq F] in
theorem prepared_best (X : Grid F) (w : Mem ℤ) (W : ℕ) (B : Choice r p)
    (z : Fin (p+p+r) → Bool)
    (h : BestBasis (twiceMat r p X)
      (workCost (prepare r p X w W).weight z) B.encode) :
    Cheapest (asMat r p X) (workCost (scaled r
      (expense (fun i : Fin p => w i.val) W)) (z ∘ number r p)) B := by
  have eq : workCost (prepare r p X w W).weight z ∘ number r p =
      workCost (scaled r (expense (fun i : Fin p => w i.val) W)) (z ∘ number r p) := by
    rw [← charges_eq r p X w W]
    rfl
  refine ⟨(twin_full X B).mp h.1,fun D hd => ?_⟩
  have v := h.2 D.encode ((twin_full X D).mpr hd)
  rw [← eq]
  rw [Choice.sum_encode,Choice.sum_encode] at v
  exact v

omit [DecidableEq F] in
theorem prepare_decode (r p : ℕ) (X : Grid F) (w : Mem ℤ) (W : ℕ) (a : Mem Bool)
    (h : Solved (prepare r p X w W) a) :
    Optimal (asMat r p X) (fun i => w i.val) (univ.filter (fun i => a i.val)) := by
  let T := univ.filter (fun i : Fin (p+p+r) => a i.val)
  obtain ⟨z,h⟩ := h
  have hb : BestBasis (twiceMat r p X) (workCost (prepare r p X w W).weight z)
      (Choice.ofIds T).encode := by rw [Choice.encode_ids]; exact h
  have u := (last_digit (prepared_best X w W (Choice.ofIds T) z hb)).1
  rwa [show (Choice.ofIds T).left = _ from Choice.left_mask r p a] at u

theorem setup_correct (x : Input F) (a : Mem Bool) (h : Solved (setup x) a) :
    x.correct a := by
  have u := prepare_decode (height x) x.pairs (capped x) x.2.2 (high x) a h
  exact ⟨(compress_free x.rows x.2.1 (x.decode a)).mp u.1,
    fun J hj => u.2 J ((compress_free x.rows x.2.1 J).mpr hj)⟩

theorem setup_complete (x : Input F) :
    CompletePairs (setup x).matrix
      (Choice.mk (∅ : Selection x.pairs) ∅ (univ : Selection (height x))).encode :=
  (twin_full (capped x) _).mpr (all_links _)

end NR53
