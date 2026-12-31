import Rank2.Large.Match
import Rank2.Large.Indexed

/-! A preparatory elimination for each colour. Both bucket keys are
computed by a full numerical map of the terminal. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Scheme
open Matrix Submodule Code Run

variable {X T C U I K : Type} [Field K] [DecidableEq K]
  [Fintype T] [Online.Address T] [Fintype C] [Online.Address C] [Fintype U] [Online.Address U] [Fintype I] [Online.Address I]
  [DecidableEq T] [DecidableEq U]
  {l : ℕ} {M : Marking X T C} {S : Finset X}
  {L : Matrix I T K} {B : C → Finset T} {cell : T → X}
  {N w H G b : ℕ} {g : Gauge K}

def bin (k : Keys X U l) (cell : T → X) (B : Finset T) (s : Bool) :
    Code (Mat I T) (Mat U B) :=
  matrix fun i j => Flow.unitEntry i (k.key s (cell j.val))

def hashing (m : Scheme N w H G) (k : Keys X U l) (cell : T → X) (B : Finset T) (s : Bool) :
    Code (Mat I T) (Mat U T) :=
  m.times (bin k cell B s) (m.times (m.pinv (getRows id ((↑) : B → T))) .arg)

def indexCode (m : Scheme N w H G) (k : Keys X U l) (cell : T → X) (B : C → Finset T) :
    Code (Mat I T) (Dense.Family (C × Bool) U T) :=
  .tab fun i => m.hashing k cell (B i.1) i.2

omit [Fintype I] [Online.Address I] [Fintype T] [Online.Address T] [DecidableEq T] in
theorem bin_ok (m : Scheme N w H G) (g : Gauge K) (b : ℕ) (L : Matrix I T K)
    (k : Keys X U l) (cell : T → X) (B : Finset T) (s : Bool)
    (hu : Fintype.card U ≤ N) (ht : Fintype.card B ≤ N) :
    m.Done g b L (bin k cell B s) (bucket K k cell B s) 1 := by
  have hr (i : U) (j : B) : Meets ((Flow.unitEntry (W := Mat I T)
      i (k.key s (cell j.val))).run (height g) L) (bucket K k cell B s i j) 9 2 := by
    simpa [bucket,Matrix.one_apply] using
      Flow.unitEntry_ok (W := Mat I T) g L i (k.key s (cell j.val))
  have hh : 2 ≤ roof N H G b 1 := by rw [roof,raiseH]; omega
  exact ⟨(matrix_meets hr).weaken (by rw [one_mul]; exact
    (Code.area m.pos hu ht (by decide)).trans m.area) hh,
    ((small_identity g U).submatrix _ _).mono hh⟩

omit [Online.Address C] in
theorem index_ok (m : Scheme N w H G) (k : Keys X U l)
    (hl : Small g b L) (hi : Fintype.card I ≤ N)
    (ht : Fintype.card T ≤ N) (hu : Fintype.card U ≤ N)
    (hh : ∀ c, (cols L).Good (B c))
    (hp : ∀ x ∈ S, M.tag x ∈ B (M.colour x)) (hc : ∀ x ∈ S, cell (M.tag x) = x) :
    ∃ A : C × Bool → Matrix U T K, Indexed k M S L A ∧
      (∀ i, Small g (roof N H G b 5) (A i)) ∧
      Meets ((m.indexCode k cell B).run (height g) L) (Dense.lift A)
        (Fintype.card C * 2 * (5*w+2)) (roof N H G b 5) := by
  have hx : m.Done g b L Code.arg L 0 := Done.start m ⟨rfl,le_rfl,le_rfl⟩ hl
  have hd (c : C) : Fintype.card (B c) ≤ N :=
    (Fintype.card_coe _).le.trans ((Finset.card_le_univ _).trans ht)
  have hr (c : C) : m.Done g b L (getRows id ((↑) : B c → T)) (pick L (B c)) 1 := by
    exact ⟨(getRows_meets g L id ((↑) : B c → T) m.pos hi (hd c)).weaken
      (by rw [one_mul]; exact m.area) (Nat.zero_le _),
      (hl.submatrix _ _).mono (roof_mono N H G b (Nat.zero_le 1))⟩
  choose z Q hQ hq using fun c => (hr c).pivot hi (hd c)
  have hv := indexed_of_inverse hp hc (fun c => Projector.left_inverse (hq c) (hh c)) k
  have hs (i : C × Bool) := (m.bin_ok g b L k cell (B i.1) i.2 hu (hd i.1)).mul
    ((hQ i.1).mul hx (hd i.1) hi ht) hu (hd i.1) ht
  refine ⟨_,hv,fun i => (hs i).expr.2,?_⟩
  rw [← Fintype.card_bool,← Fintype.card_prod]
  exact Code.tab_meets (fun i => (hs i).expr.1)

end Rank2.Large.Scheme
