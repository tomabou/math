import NR53.Stamp
import NR53.ByDigit

/-! Digit boundary representation. The tree is read by its cut indicators.
Only labels, matrices, and scalar arrays cross the boundary. Maps used to
verify a quotient and the lower bound are proof objects, never an input. -/
set_option autoImplicit false
namespace NR53.Phase
open Finset
variable {F : Type} [Field F] [DecidableEq F] {ε : ℝ} {d : ℕ}

abbrev TreeData := ℕ × Mem ℤ × Mem (Mem Bool) × Mem ℕ
abbrev Aux (F : Type) := Mem Bool × (ℕ × Grid F) × TreeData
abbrev Carry (F : Type) := Mem Bool × Aux F

def readTree (m : ℕ) (t : TreeData) : Prices m t.1 :=
  ⟨fun i => t.2.1 i.val,fun j => univ.filter (fun i => t.2.2.1 j.val i.val),
    fun j => t.2.2.2 j.val⟩

def plainTree : TreeData := (0,(fun _ => 0),(fun _ _ => false),fun _ => 0)

theorem plain_price (r : ℕ) : readTree r plainTree = emptyPrice r := by
  simp [readTree,emptyPrice,plainTree]

def extra (a : Carry F) := a.2.2.1.1
def physical (x : Input F) (a : Carry F) :=
  asMat (x.rows+extra a+extra a) (x.pairs+extra a) a.2.2.1.2
def prices (x : Input F) (a : Carry F) :=
  readTree (x.rows+extra a+extra a) a.2.2.2

def Invariant (x : Input F) (a : Carry F) : Prop :=
  Stamp x.matrix (markedCost x.weight (x.decode a.2.1)) (x.decode a.1)
    (physical x a) (prices x a)

omit [DecidableEq F] in
theorem Invariant.solved {x : Input F} {a : Carry F} (h : Invariant x a) :
    Solved x a.1 :=
  ⟨fun j => decide (j ∈ x.decode a.2.1),Stamp.optimal h⟩

def links (x : Input F) :=
  tab false x.pairs (fun j => decide (j < x.pairs - x.rows / 2) == false)

def seed (x : Input F) : Carry F :=
  (links x,noneChosen,(0,x.2.1),plainTree)

theorem links_eq (i : Active F) :
    (frame i 0).decode (links (frame i 0)) =
      (⟨∅,∅,univ⟩ : Choice (height i.val) i.val.pairs).encode := by
  let r := height i.val
  let p := i.val.pairs
  let W := (⟨∅,∅,univ⟩ : Choice r p)
  change univ.filter (fun j : Fin (p+p+r) =>
    tab false (p+p+r) (fun k => decide (k < p+p+r - (r+r) / 2) == false) j.val) = W.encode
  ext j
  rw [mem_filter,tab_in _ _ j.isLt]
  obtain ⟨k,rfl⟩ := (number r p).surjective j
  rw [W.encode_lt]
  rcases k with (j|j)|j <;>
    simp [W,Choice.keys] <;> simp only [number_left,number_right,number_link] <;> omega

theorem seed_ok (i : Active F) : Invariant (frame i 0) (seed (frame i 0)) := by
  have basis : CompletePairs (frame i 0).matrix ((frame i 0).decode (links (frame i 0))) := by
    rw [links_eq]
    exact (twin_full (capped i.val) _).mpr (all_links _)
  have w : markedCost (frame i 0).weight ((frame i 0).decode noneChosen) = fun _ => 0 := by
    rw [frame_zero]
    funext j
    simp [markedCost,workCost,mark,Input.decode,noneChosen]
  change Stamp (h := 0) (frame i 0).matrix
    (markedCost (frame i 0).weight ((frame i 0).decode noneChosen))
    ((frame i 0).decode (links (frame i 0))) (frame i 0).matrix
    (readTree (frame i 0).rows plainTree)
  rw [w,plain_price]
  exact first_stamp basis

theorem paid_seed (hε : 0 < ε) :
    Paid F (fun i : Active F => frame i 0) (fun i => seed (frame i 0))
      (allowance ε d) := by
  let a := fun i : Active F => frame i 0
  have h := budget F hε d
  have z := Fixed.var (F := F) (X := Input F)
  have t := Fixed.var (F := F) (X := Input F × ℕ)
  have b := t.fst.fst.snd.dec (t.fst.fst.fst.quot (Fixed.num 2))
  have cell := Fixed.branch (t.snd.lt b) (.bit false) (.bit true)
  have q : Paid F a (fun i => links (a i)) (allowance ε d) := by
    apply Paid.grow _ 2 (by intro i; exact le_rfl)
    let T := fun i => ((2:ℕ):ℝ)*allowance (F := F) ε d i
    have ht : Budget T := h.grow (fun i => le_mul_of_one_le_left (h.nonneg i) (by norm_num))
    apply (Fixed.payTab z.fst.snd (.bit false) cell a ht ?_).congr
    · intro i
      funext j
      simp [links,Input.pairs,Input.rows]
      rfl
    · intro i
      have le : (a i).pairs ≤ 2*width i := by
        change i.val.pairs+i.val.pairs+height i.val ≤ _
        unfold width height; omega
      exact (Nat.cast_le.mpr le).trans (by
        rw [Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left (covers_width i d hε) (by positivity))
  have tree := (Fixed.num (F := F) (X := Input F) 0).pair ((Fixed.int 0).empty.pair
    ((Fixed.bit false).empty.empty.pair (Fixed.num 0).empty))
  exact q.pair (((Fixed.bit false).empty.pair
    (((Fixed.num 0).pair z.snd.fst).pair tree)).paid a h)

end NR53.Phase
