import Rank2.Large.Order
import Rank2.Large.Meeting

/-! Keep every coordinate outside the moved blocks. Selected coordinates are read directly from the alphabet output. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.Large.Batch
open Matrix Finset Module Run Code Scheme Polynomial Transfer Pencil

variable {d m n p r G b h : ℕ} {I J K : Type} [Field K] [DecidableEq K]
  [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [DecidableEq I] [DecidableEq J]
  {R Z : ℕ[X]} {g : Gauge K} {z : Fin d → K} {t : Fin m → K}
  {D : Instance m I J K} {S W : Finset (Fin m)}
  {L : Matrix I (Line m) K} {u : Resources d m r G R Z} {a : Named m r}
  {v₀ : Data n p m K} {s : Support m} {P : Matrix (Fin p) (Fin n) K}
  {J' : Type} [Fintype J'] [Online.Address J'] [DecidableEq J'] {T : Instance m I J' K}
  {E : Matrix a.F I K} {x y t' : Fin m → K}
  {N w H : ℕ} {k : Scheme N w H G}
  {V : Wire} {ξ : V K}


namespace Meeting

def overlay (W : Finset (Fin m)) : Code (Both (Point m) (Point m)) (Point m) :=
  .keep (PutMask.buildSet W) (.tab fun i =>
    .cond (.atIdx .snd i) (.atIdx (.seq .fst .snd) i) (.atIdx (.seq .fst .fst) i))

theorem overlay_ok (g : Gauge K) (t y : Fin m → K) (W : Finset (Fin m)) :
    Meets ((overlay W).run (height g) (t,y)) (replace W t y) (m*13) 0 := by
  let A := Both (Point m) (Point m)
  let v : Both A (Mask m) K := ((t,y),PutMask.bits W)
  have hb : Meets ((Code.snd : Code (Both A (Mask m)) _).run (height g) v)
      (PutMask.bits W) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have ht : Meets ((Code.seq .fst .fst : Code (Both A (Mask m)) _).run (height g) v)
      t 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hy : Meets ((Code.seq .fst .snd : Code (Both A (Mask m)) _).run (height g) v)
      y 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hs := PutMask.buildSet_ok W (height g) (W := A) (t,y)
  refine (Code.keep_meets hs (Code.tab_meets (w := 5) (b := 0) ?_)).weaken
    (by rw [Fintype.card_fin];omega) le_rfl
  intro i
  have hp := PutMask.read_ok hb i
  by_cases hi : i ∈ W
  · rw [replace,ite_eq_left hi]
    exact Code.cond_meets (hp.yes hi) (atIdx_meets i hy)
  · rw [replace,ite_eq_right hi]
    exact Code.cond_meets (hp.no hi) (atIdx_meets i ht)

def write (u : Resources d m r G R Z) (a : Named m r) (I J J' : Type)
    [Fintype I] [Online.Address I] [Fintype J'] [Online.Address J'] : Code (In d m I J J') (Point m) :=
  (Code.pair (.seq .snd .fst) (meet u a I J J')).seq (overlay a.W)

omit [DecidableEq K] in
theorem alphabet (hz : Stage.Alphabet g h z) (hb : h ≤ b) : Stage.Alphabet g b z :=
  ⟨hz.1,fun i => (hz.2 i).trans hb⟩

omit [DecidableEq I] [DecidableEq J] [DecidableEq J'] [Fintype J] [Online.Address J] in
theorem write_ok (u : Resources d m r G R Z) (ha : a.Valid D.L S)
    (hd : D.Small g b) (ht : T.Small g b) (ht₀ : Stage.Bounded g h t)
    (hi : Fintype.card I ≤ 4*width m) (hj : Fintype.card J' ≤ 4*width m)
    (hb : 2 ≤ b) (hz : Stage.Alphabet g h z) (hh : h ≤ b)
    (hx : Stage.Bounded g b x) (hr : gained T x r) (hw : Within a.W x) :
    ∃ t', Stage.Bounded g h t' ∧ (∃ y, t' = t + y ∧ Joint D T a y) ∧
      Meets ((write u a I J J').run (height g) (z,t,D.data,T.data,x)) t'
        (work m r (r^7205)+m*13)
        (peak m r (r^3201) (r^3202) (G*(4*r^3201)) b Z) := by
  obtain ⟨y,hy,hJ,hM⟩ := meet_ok u ha hd ht (fun i => (ht₀ i).trans hh) hi hj hb
    (alphabet hz hh) hx hr hw
  have ht' : Meets (((Code.snd.seq .fst) : Code (In d m I J J') _).run (height g)
      (z,t,D.data,T.data,x)) t 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  refine ⟨replace a.W t y,replace_bound ht₀ hz.2 hy _,⟨_,?_,hJ⟩,?_⟩
  · unfold changeAt
    abel
  · exact (Code.seq_meets (pair_meets ht' hM) (overlay_ok g t y a.W)).weaken
      (by omega) (by omega)

end Meeting
end Rank2.Large.Batch
