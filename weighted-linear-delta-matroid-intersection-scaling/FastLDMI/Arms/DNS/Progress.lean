import FastLDMI.Arms.DNS.Query
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Amortized query bound

A fully visited segment either reveals a mismatch or makes a new
proportionality discovery. The former is paid from the output size
at that depth. The latter consumes a unit of relabeling potential.
-/

namespace Seg
variable {C : Cells V} {f : V → Option V} {L R T : Seg V}
    {l u' v' : List V} [DecidableEq K]
variable {c : K} {b : ℕ}

variable {a z : Reply V}

def recorded (C : Cells V) (i j : V) (s : Finset V) (k m : ℕ) :=
  (record C i j m).time + 1000*(record C i j m).result.credit s k + 300 ≤
    1000*C.credit s k + 304*m

theorem record_progress (g : C.Valid B s u) (w : Witness B s u f)
    (p : i ∈ s) (q : j ∈ s) (e : (known B C f i j c).result ≠ true)
    (h : s.card ≤ 2^k) (r : m = 0 → Identical B u i j c) :
    (record C i j m).result.Valid B s u ∧ recorded C i j s k m := by
  by_cases y : m = 0
  · obtain ⟨d,l⟩ := known_false w p q e (r y)
    have v := g.fuse p q d l h
    simp only [recorded,record,if_pos y]
    refine ⟨v.valid,?_⟩
    have m := v.paid
    simp only [steps,List.length_cons,List.length_nil]
    omega
  simp only [recorded,record,if_neg y,steps,List.length_cons,List.length_nil]
  exact ⟨g,by omega⟩

omit [DecidableEq V] [DecidableEq K] in
theorem account {a b d v w r e t m j x y n : ℕ}
    (p : a+v ≤ w+100+500*n*x) (q : b+r ≤ e+100+500*n*y) (c : t ≤ 22)
    (d' : d+1000*m+300 ≤ 1000*j+304*(x+y)) :
    t+a+b+(4+10*x)+d+overhead+(1000*m+v+r) ≤
      1000*j+w+e+100+500*(n+1)*(x+y) := by
  rw [show overhead = 48 by rfl]
  rw [Nat.mul_succ,add_mul,mul_add,mul_add]
  omega

theorem finish_ok (g : C.Valid B s (L.live ∪ R.live))
    (w : Witness B s (L.live ∪ R.live) f) (p : i ∈ s) (q : j ∈ s)
    (h : s.card ≤ 2^k) (v : L.cover.length = m) (d : (L.cover ++ R.cover).Nodup)
    (e : (known B C f i j c).result ≠ true) (u : 0 < b)
    (y : Answer B s n k L i j c b a) (r : Answer B s n k R i j c (b-a.result.2.length) z) :
    Answer B s (n+1) k (.fork m C f L R) i j c b
      (finish m C f i j a z (known B C f i j c).time) := by
  have l := y.sample.append (diff_apart B (apart d) i j c) r.sample
  rw [← diff_union] at l
  obtain ⟨o,t⟩ := record_progress g w p q e h
    (m := (a.result.2 ++ z.result.2).length) (exact_or_filled l u)
  have j' : a.result.1.live ∪ z.result.1.live = L.live ∪ R.live := by rw [y.live,r.live]
  simp only [finish,paste_result]
  refine ⟨.fork y.ready r.ready (y.cover.symm ▸ v) (by rw [y.cover,r.cover];exact d)
    (by rw [j']; exact o) (by rw [j']; exact w),?_,j',l,?_⟩
  · rw [Seg.cover,Seg.cover,y.cover,r.cover]
  unfold recorded at t
  rw [List.length_append] at t
  simp only [pot,paste_time,List.length_append]
  exact account y.time r.time (known_cost _ _ _ _ _ _) t

theorem Ready.collect (p : Ready B s n T) (a : i ∈ s) (z : j ∈ s)
    (m : s.card ≤ 2^k) (c : K) (b : ℕ) :
    Answer B s n k T i j c b (T.collect B i j c b) := by
  induction p generalizing b with
  | leaf => exact leafCheck_ok _ _ _ _ _ _ _ _ _ _
  | @fork n u C f L R A D v d g w l r =>
    have p := Ready.fork A D v d g w
    rw [Seg.collect]
    by_cases t : b = 0
    · subst b
      rw [if_pos rfl]
      exact standby_ok k p (Sample.zero _) (by decide)
    rw [if_neg t]
    by_cases y : (known B C f i j c).result = true
    · simp only [if_pos y]
      refine standby_ok k p ?_ (known_cost _ _ _ _ _ _)
      rw [Seg.live,diff_empty.mpr (known_true g w a z y)]
      exact Sample.nil _
    simp only [if_neg y]
    exact finish_ok g w a z m v d y (Nat.pos_of_ne_zero t) (l _) (r _)

end Seg

end FastLDMI.Arms.DNS
