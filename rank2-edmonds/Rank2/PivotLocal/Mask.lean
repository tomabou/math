import Rank2.PivotLocal.Phase

/-! Zero the left factor on inactive blocks. The numerical and symbolic matrices then use the same all-variable update. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.PivotLocal
open Large Matrix Finset Module Run Code Scheme Transfer Pencil Polynomial

variable {d n p m s f w H H' G b h k v a t : ℕ}
  {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {v₀ : Data n p m K}
  {z : Fin d → K} {x y x' : Fin m → K} {D D' : Scene n p m K}
  {P : ℕ[X]} {c : Rig s f w H G H'} {q : Local.Improve.Step d n p m}
  {S : Support m} {N : ℕ}

namespace Masking

def restrict (v₀ : Data n p m K) (S : Support m) : Data n p m K :=
  (v₀.1,(fun i j k => if S i then v₀.2.1 i j k else 0),v₀.2.2)

omit [DecidableEq K] in
theorem entry_eq (v₀ : Data n p m K) (S : Support m) (i : Fin m) (j : Fin n) (k : Fin p) :
    entry (restrict v₀ S) i j k = if S i then entry v₀ i j k else 0 := by
  cases h : S i <;> simp [entry,restrict,h]

omit [DecidableEq K] in
theorem point (v₀ : Data n p m K) (S : Support m) (x : Fin m → K) :
    atPoint (restrict v₀ S) (Support.all m) x = atPoint v₀ S x := by
  ext i j
  simp only [atPoint,Matrix.of_apply,Support.all,↓reduceIte,entry_eq]
  congr 1
  exact sum_congr rfl fun k _ => by cases h : S k <;> simp

omit [DecidableEq K] in
theorem symbolic_eq (v₀ : Data n p m K) (S : Support m) :
    symbolic (restrict v₀ S) (Support.all m) = symbolic v₀ S := by
  apply Matrix.ext
  intro i j
  simp only [symbolic,Matrix.of_apply,Support.all,↓reduceIte,entry_eq]
  congr 1
  exact sum_congr rfl fun k _ => by cases h : S k <;> simp

omit [DecidableEq K] in
theorem close_iff (v₀ : Data n p m K) (S : Support m) (x : Fin m → K) (a : ℕ) :
    Stage.Close v₀ S x a ↔ Team.gap (restrict v₀ S) x ≤ a := by
  unfold Stage.Close Team.gap score numeric Pencil.rank
  rw [point,symbolic_eq]
  omega

omit [DecidableEq K] in
theorem input (hv : InputBound g b v₀) (hb : 2 ≤ b) (S : Support m) :
    InputBound g b (restrict v₀ S) := by
  refine ⟨hv.1,?_,hv.2.2⟩
  intro i j
  change height g (if S j.1 then v₀.2.1 j.1 i j.2 else 0) ≤ b
  split
  · exact hv.2.1 i j
  · exact (height_zero g).trans hb

def read (d n p m : ℕ) : Code (SearchInput d n p m) (Mat (Fin n) (Line m)) :=
  matrix fun i j =>
    .cond (.atIdx (.seq .snd (.seq .snd .fst)) j.1)
      (Code.get (.atIdx (.seq .snd (.seq .fst (.seq .snd .fst))) j.1) i j.2)
      (.lit false)

def stack (d n p m : ℕ) : Code (SearchInput d n p m) (Large.Batch.Evaluate.Input n p m) :=
  .pair (.pair (.seq .snd (.seq .fst .fst)) (.pair (read d n p m)
    (matrix fun i j => Code.get (.atIdx (.seq .snd (.seq .fst (.seq .snd .snd))) i.1) i.2 j)))
    (.seq .snd (.seq .snd .snd))

theorem read_ok (z : Fin d → K) (v₀ : Data n p m K) (S : Support m) (x : Fin m → K)
    (g : Gauge K) (hn : 0 < N) (hi : Fintype.card (Fin n) ≤ N)
    (hm : Fintype.card (Line m) ≤ N) :
    Reads g (read d n p m) (z,v₀,S,x) (Pencil.u (restrict v₀ S)) (13*(N*N)) 2 := by
  refine Reads.weaken (w := matCost (Fintype.card (Fin n)) (Fintype.card (Line m)) 9)
    (H := 2) (matrix_meets ?_) (Code.area hn hi hm (by decide)) le_rfl
  intro i j
  let ξ : SearchInput d n p m K := (z,v₀,S,x)
  have he : Meets (((Code.atIdx (.seq .snd (.seq .snd .fst)) j.1) :
      Code (SearchInput d n p m) _).run (height g) ξ) (S j.1) 2 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  refine (Code.cond_meets (w' := 6) (b' := 2) he ?_).weaken le_rfl le_rfl
  change Meets _ (if S j.1 then v₀.2.1 j.1 i j.2 else 0) 6 2
  split
  · exact ⟨rfl,le_rfl,Nat.zero_le _⟩
  · exact ⟨rfl,by change 1 ≤ 6; decide,height_zero g⟩


theorem stack_ok (z : Fin d → K) (v₀ : Data n p m K) (S : Support m) (x : Fin m → K)
    (g : Gauge K) (hn : 0 < N) (hi : Fintype.card (Fin n) ≤ N)
    (hj : Fintype.card (Fin p) ≤ N) (hm : Fintype.card (Line m) ≤ N) :
    let a := restrict v₀ S
    Meets ((stack d n p m).run (height g) (z,v₀,S,x)) ((base a,Pencil.u a,Pencil.v a),x)
      (26*(N*N)) 2 := by
  let ξ : SearchInput d n p m K := (z,v₀,S,x)
  let a := restrict v₀ S
  have hB : Meets (((Code.snd.seq (.seq .fst .fst)) : Code (SearchInput d n p m) _).run
      (height g) ξ) (base a) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hV : Reads g (matrix fun i j =>
      Code.get (.atIdx (.seq .snd (.seq .fst (.seq .snd .snd))) i.1) i.2 j :
      Code (SearchInput d n p m) (Mat (Line m) (Fin p))) ξ (Pencil.v a) (13*(N*N)) 0 :=
    Reads.weaken (w := matCost (Fintype.card (Line m)) (Fintype.card (Fin p)) 6)
      (H := 0) (matrix_meets (fun _ _ => ⟨rfl,le_rfl,le_rfl⟩))
      (Code.area hn hm hj (by decide)) le_rfl
  have ht : Meets (((Code.snd.seq (.seq .snd .snd)) : Code (SearchInput d n p m) _).run
      (height g) ξ) x 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hU := read_ok z v₀ S x g hn hi hm
  exact (pair_meets (pair_meets hB (pair_meets hU hV)) ht).weaken (by omega) le_rfl

end Masking
end Rank2.PivotLocal
