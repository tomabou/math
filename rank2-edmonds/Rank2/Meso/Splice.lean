import Rank2.Meso.Address

/-! Join updated columns and newly requested columns using the computed
old-column mask. The right-hand side to fetch is determined by a scan
of the marks, which includes the degenerate case of no missing columns. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Meso.Cache
open Matrix Run Code Large

variable {I J K : Type} [Fintype I] [Fintype J] [DecidableEq J]
  [Field K] [DecidableEq K] {W : Wire} {x : W K} {h : K → ℕ}
  {w t u b d : ℕ} {e f s : Finset J} {a c : Marks J} {N : Matrix I J K}

abbrev Pair (I : Type) (e s : Finset J) :=
  Both (Table J Flag) (Both (Mat I e) (Mat I s))

def transfer (I : Type) [Fintype I] (e f s : Finset J) (r : ↥f → Source e s) :
    Code (Pair I e s) (Mat I f) :=
  matrix fun i j => match r j with
    | some (.inl k) => Code.get (.seq .snd .fst) i k
    | some (.inr k) => Code.get (.seq .snd .snd) i k
    | none => .lit false

def splice (I : Type) [Fintype I] (e f s : Finset J) :
    Code (Pair I e s) (Mat I f) :=
  (registry e f s .fst).route (transfer I e f s)

theorem splice_ok (N : Matrix I J K) (e f : Finset J) (h : K → ℕ)
    (hj : Fintype.card J ≤ w) (hf : Fintype.card J * f.card ≤ w) :
    Meets ((splice I e f (f \ e)).run h
        (PutMask.bits e,N.submatrix id Subtype.val,N.submatrix id Subtype.val))
      (N.submatrix id Subtype.val) (13*w+matCost (Fintype.card I) f.card 4) 0 := by
  let z : Pair I e (f \ e) K :=
    (PutMask.bits e,N.submatrix id Subtype.val,N.submatrix id Subtype.val)
  have hb : Meets ((Code.fst : Code (Pair I e (f \ e)) _).run h z)
      (PutMask.bits e) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have he : Meets ((Code.seq .snd .fst : Code (Pair I e (f \ e)) _).run h z)
      (N.submatrix id Subtype.val) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hs : Meets ((Code.seq .snd .snd : Code (Pair I e (f \ e)) _).run h z)
      (N.submatrix id Subtype.val) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hr := registry_ok hb hj hf
  refine hr.route (f := transfer I e f _) (b := 0) ?_
  unfold transfer
  rw [← Fintype.card_coe f]
  refine Code.tab_meets (w := Fintype.card f*(4+2)) ?_
  intro i
  refine Code.tab_meets (w := 4) ?_
  intro j
  dsimp only
  by_cases hi : j.val ∈ e
  · rw [origin,dite_eq_left hi]
    exact Code.atIdx_meets ⟨j.val,hi⟩ (Code.atIdx_meets i he)
  · rw [origin,dite_eq_right hi]
    exact Code.atIdx_meets ⟨j.val,Finset.mem_sdiff.mpr ⟨j.property,hi⟩⟩ (Code.atIdx_meets i hs)

def refill (f : Finset J) (a c : Marks J) (old : Code W (Mat I e))
    (pull : ∀ s : Finset J, Code W (Mat I s)) : Code W (Mat I f) :=
  withDemand a c fun s => .seq
    (.pair (.seq .snd .fst) (.pair (.seq .fst old) (.seq .fst (pull s))))
    (splice I e f s)

theorem refill_ok (ha : a.For e w) (hc : c.For f w)
    (hj : Fintype.card J ≤ w) (hf : Fintype.card J*f.card ≤ w) {old : Code W (Mat I e)}
    {pull : ∀ s : Finset J, Code W (Mat I s)}
    (he : Meets (old.run h x) (N.submatrix id Subtype.val) t b)
    (hs : Meets ((pull (f \ e)).run h x) (N.submatrix id Subtype.val) u d) :
    Meets ((refill f a c old pull).run h x) (N.submatrix id Subtype.val)
      (35*w+(t+u+matCost (Fintype.card I) f.card 4)) (max b d) := by
  let z : Marked W J K := (x,PutMask.bits e,PutMask.bits f)
  have hm : Meets ((Code.seq .snd .fst : Code (Marked W J) _).run h z)
      (PutMask.bits e) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hx : Meets ((Code.fst : Code (Marked W J) _).run h z) x 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hh := seq_meets (pair_meets hm (pair_meets (seq_meets hx he) (seq_meets hx hs)))
    (splice_ok N e f h hj hf)
  simp only [zero_add,zero_max,max_zero] at hh
  refine (withDemand_ok (p := fun s => .seq
    (.pair (.seq .snd .fst) (.pair (.seq .fst old) (.seq .fst (pull s))))
    (splice I e f s)) ha hc hj hh).weaken (by omega) le_rfl

end Rank2.Meso.Cache
