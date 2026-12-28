import GMP.Graphic.Restriction

/-!
# One normalization for an entire route of equal exposures

We keep a solution with zero reader. Before the first drop in the
cutoff we also carry a solution with reader one (initially the kernel
vector). Its restriction still has reader one, so it forces the local
reader to see the kernel at the first drop. Below the drop the incoming
solution already has zero terminal coefficient. Neither intermediate
kernels nor a list of changes of normalization are needed.
-/

namespace GMP.Graphic.Shell

open Matrix

variable {A : Type} {H K : Shell A} {e : A} {v : Vec H.I} {f : ℤ}

structure Normal (H : Shell A) (e : A) (f : ℤ) (v : Vec H.I) : Prop where
  above : H.t < f
  valid : H.Valid f v
  zero : H.out v e = 0
  track : H.Small v ∨ ∃ u, H.Valid f u ∧ H.out u e = 1

def adjust (H : Shell A) (e : A) (v : Vec H.I) := v - H.out v e • H.w

theorem Reader.adjust (h : H.Reader e) (hf : H.t < f) (ok : H.Valid f v) :
    H.Normal e f (H.adjust e v) := by
  refine ⟨hf, ok.sub _, ?_, Or.inr ⟨H.w, H.valid_w f, h.one⟩⟩
  simp [Shell.adjust,out_sub,h.one]

theorem Normal.low (n : H.Normal e f v) (r : H.ReadsLow e) : H.Low f v := by
  by_cases hj : H.day - f < H.t
  · rcases n.track with s|⟨u,ok,one⟩
    · exact n.valid.small_low s
    · have hu := r.decompose n.above hj ok
      have ne : H.beta e ≠ 0 := by
        intro h
        simp [h, one] at hu
      have hz := r.decompose n.above hj n.valid
      exact H.exposed.normalized n.valid.above
        ((mul_eq_zero.mp (hz.symm.trans n.zero)).resolve_right ne)
  · exact n.valid.low (le_of_not_gt hj)

structure Step (H K : Shell A) (e : A) extends Restriction H K where
  same : K.t = H.t
  includes : inside e

namespace Step

variable (a : Step H K e)

include a in
theorem reads (r : K.ReadsLow e) : H.ReadsLow e :=
  a.toRestriction.reads a.same a.includes r

theorem move (n : H.Normal e f v) (r : K.ReadsLow e) :
    K.Normal e f (a.down v) := by
  have hf := a.same.trans_lt n.above
  have hb := a.occupied.trans hf
  have lo := n.low (a.reads r)
  refine ⟨hf, a.valid hb n.valid lo, (a.original hb lo a.includes).trans n.zero, ?_⟩
  rcases n.track with s|⟨u,ok,one⟩
  · exact .inl (a.small a.same s)
  · by_cases hj : H.day - f < H.t
    · exact .inl (a.small a.same (Low.toSmall lo hj))
    · have hu := ok.low (le_of_not_gt hj)
      exact .inr ⟨_,a.valid hb ok hu,(a.original hb hu a.includes).trans one⟩

theorem disappear (n : H.Normal e f v) (r : K.ReadsLow e) (hj : H.day-f = H.t) :
    (a.down v) K.terminal = 0 := by
  have lo := (a.move n r).low r
  exact lo K.terminal (show K.day-f < K.t by rw [a.same,← hj]; exact sub_lt_sub_right a.earlier f)

end Step

/-- The route may end at the branching node before the bottom of
the chain used to construct the reader. -/
inductive Route (e : A) : Shell A → Shell A → Type 1 where
  | nil (H : Shell A) : Route e H H
  | cons {H J K : Shell A} : Step H J e → Route e J K → Route e H K

namespace Route

def down : {H K : Shell A} → Route e H K → Vec H.I → Vec K.I
  | _, _, .nil _, v => v
  | _, _, .cons a t, v => t.down (a.down v)

theorem reads (p : Route e H K) (r : K.ReadsLow e) : H.ReadsLow e := by
  induction p with
  | nil => exact r
  | cons a _ ih => exact a.reads (ih r)

theorem move (p : Route e H K) (n : H.Normal e f v) (r : K.ReadsLow e) :
    K.Normal e f (p.down v) := by
  induction p with
  | nil => exact n
  | cons a p ih => exact ih (a.move n (p.reads r)) r

theorem normalized (p : Route e H K) (h : H.Reader e) (r : K.ReadsLow e)
    (hf : H.t < f) (ok : H.Valid f v) :
    K.Low f (p.down (H.adjust e v)) :=
  (p.move (h.adjust hf ok) r).low r

end Route
end GMP.Graphic.Shell
