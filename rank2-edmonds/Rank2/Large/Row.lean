import Rank2.Large.CoordScatter
import Rank2.Large.NextGroup

/-! The backward traversal transports a single row. Its common
denominator only acquires one further factor for each small matrix
multiplied on the right. Restriction and padding keep this same
denominator. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Row
open Matrix Finset Module Run Code

variable {m n b h d : ℕ} {I J T K : Type} [Field K] {g : Gauge K}
  {G : Finset (Fin m)} {A : Matrix I J K} {B : Matrix J T K}
  {R : Matrix Unit (Line m) K} {V : Matrix Unit (Line G.card) K}

def Short (g : Gauge K) (b : ℕ) (A : Matrix I J K) := ∃ d, Panel g d b A

theorem Short.mono (h : Short g b A) {c : ℕ} (hc : b ≤ c) : Short g c A := by
  obtain ⟨d,hd⟩ := h
  exact ⟨d,hd.mono hc⟩

theorem Short.small (h : Short g b A) : Small g (b+2) A := by
  obtain ⟨d,hd⟩ := h
  exact hd.height_le

def increment (n h : ℕ) := vol n h + n

theorem Short.act [Fintype J] [Fintype T] (ha : Short g b A) (hb : Small g h B)
    (hj : Fintype.card J ≤ n) (ht : Fintype.card T ≤ n) :
    Short g (b + increment n h) (A*B) := by
  obtain ⟨d,hd⟩ := ha
  obtain ⟨e,he⟩ := hb.panel hj ht
  exact ⟨_,(hd.mul he).mono (by unfold increment; omega)⟩

theorem Short.restrict (h : Short g b R) (G : Finset (Fin m)) :
    Short g b (R*(axis K G)ᵀ) := by
  obtain ⟨d,hd⟩ := h
  rw [mul_axis]
  exact ⟨d,hd.pos,hd.bound,fun i j => hd.entry i (label G j)⟩

theorem at_label (V : Matrix Unit (Line G.card) K) (i : Line G.card) :
    (V*axis K G) () (label G i) = V () i := by
  have he : (V*axis K G)*(axis K G)ᵀ = V := by
    rw [Matrix.mul_assoc,axis_short,Matrix.mul_one]
  rw [mul_axis] at he
  exact congrFun (congrFun he ()) i

theorem off (V : Matrix Unit (Line G.card) K) {i : Line m} (hi : i.1 ∉ G) :
    (V*axis K G) () i = 0 := by
  have he : (V*axis K G)*proj K G = V*axis K G := by
    rw [Matrix.mul_assoc,axis_proj]
  rw [← he,mul_proj,ite_eq_right hi]

theorem Short.lift (h : Short g b V) : Short g b (V*axis K G) := by
  obtain ⟨d,hd⟩ := h
  refine ⟨d,hd.pos,hd.bound,?_⟩
  rintro ⟨⟩ i
  by_cases hi : i.1 ∈ G
  · obtain ⟨j,rfl⟩ := label_onto hi
    rw [at_label]
    exact hd.entry _ _
  · rw [off _ hi]
    exact Fits.zero g hd.pos hd.bound

def extend (t : CompactIndex.Book G) : Code (Mat Unit (Line G.card)) (Mat Unit (Line m)) :=
  .seq (.pair (.tab fun _ => .lit false) (.atIdx .arg ()))
    (.tab fun _ => CompactIndex.writeBack t.outer)

theorem extend_ok [DecidableEq K] (g : Gauge K) (V : Matrix Unit (Line G.card) K) :
    Reads g (extend (CompactIndex.canonical G)) V (V*axis K G)
      (matCost 1 (m*2) 4 + (4*Fintype.card (Line G.card)+2)) 2 := by
  have hz : Meets ((Code.tab fun _ : Line m => .lit false :
      Code (Mat Unit (Line G.card)) (Table (Line m) Scalar)).run (height g) V)
      (0 : Line m → K) (Fintype.card (Line m)*3) 2 := by
    exact Code.tab_meets (w := 1) fun _ => ⟨rfl,le_rfl,height_zero g⟩
  have hv : Meets ((Code.atIdx .arg () : Code (Mat Unit (Line G.card)) _).run
      (height g) V) (V ()) 2 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hh (j : Unit) : Meets ((CompactIndex.writeBack (label G)).run
      (height g) ((0 : Line m → K),V ())) ((V*axis K G) j) (Fintype.card (Line G.card)*4) 0 := by
    cases j
    apply CompactIndex.writeBack_ok (label_inj G)
    · exact at_label V
    · intro i hi
      apply off V
      intro ht
      obtain ⟨j,hj⟩ := label_onto ht
      exact hi j hj.symm
  have hw := seq_meets (pair_meets hz hv) (Code.tab_meets hh)
  rw [line_size,Fintype.card_unit] at hw
  exact hw.weaken (by unfold matCost; omega) (by decide)

end Rank2.Large.Row
