import FastLDMI.TS2.Flat.Mask
import FastLDMI.TS2.Strip.Bound

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms
noncomputable section
namespace Flat

open TF Dag
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time roll_val roll_le tab_val tab_le
  test test_val test_time)
open Star (unitVec)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {s t u v w : Finset V}
    {d : Axis V} {f g r : V → K} {i j : V} {a b c : K} {n k l m o : ℕ}
    {X Y : Site V K} {P Q : List (Site V K)} {E : Engine V K} {F : Book V K n}

variable [DecidableEq K] {H : Fin n → List V} {Z y : List V} {R : List (List V)}

variable {L : List (Line V K)} {x : Line V K} {T : List V}

variable {J : Api V K}

variable {I : Type} [Fintype I] [DecidableEq I] {p : Strip.Rig I V}
    {U : I → Finset V} {M C : ℕ}

structure Queries (h : V → V) (B : Matrix V V K) (f : V → K) (U : I → Finset V) : Prop where
  whole : ∀ i, Whole h (U i)
  exact : ∀ r, hit h B univ f r ↔ ∃ i, KernelTest B (U i) f r

def tap (p : Strip.Rig I V) (R : List (List V)) (i : I) := do
  let j ← read p.δ i
  readSet p.u R j.val

def requests (p : Strip.Rig I V) (R : List (List V)) := tab p.d (tap p R)

theorem requests_val (p : Strip.Rig I V) (R : List (List V)) (i : I) :
    (requests p R).val i = (get (p.δ i).val R).val.toFinset :=
  read_val p.u R _

theorem requests_ok (z : Cards h B f R) (q : p.n ≤ p.k) :
    Queries h B f (requests p R).val := by
  constructor
  · intro i
    rw [requests_val]
    rcases found (p.δ i).val R with a|a
    · rw [a,List.toFinset_nil];exact Whole.empty _
    exact (z.legal _ a).2.whole
  intro r
  constructor
  · intro t
    obtain ⟨Z,y,u⟩ := (z.exact r).mp t
    obtain ⟨i,v⟩ := z.contains y
    let j : Fin p.k := ⟨i.val,i.isLt.trans_le ((Strip.dimension p.α).le.trans q)⟩
    refine ⟨p.δ.symm j,?_⟩
    rw [requests_val,p.δ.apply_symm_apply]
    change KernelTest B (get i.val R).val.toFinset f r
    rwa [v]
  rintro ⟨i,m⟩
  exact ⟨_,subset_univ _,by
    rw [requests_val]
    rcases found (p.δ i).val R with a|a
    · rw [a,List.toFinset_nil];exact Whole.empty _
    exact (z.legal _ a).2.whole,m⟩

theorem tap_time (z : Cards h B f R) (p : Strip.Rig I V) (i : I) :
    (tap p R i).time ≤ 18+23*p.n+8*p.k := by
  have c := mask_time p.u (get (p.δ i).val R).val
  have x := z.len (p.δ i).val
  have y := get_time (p.δ i).val R
  rw [Strip.axis p.u p.α] at c
  rw [Strip.dimension p.α] at x
  have t := (p.δ i).isLt
  simp only [tap,bind_time,Pulse.read,readSet]
  omega

theorem requests_time (z : Cards h B f R) (p : Strip.Rig I V) :
    (requests p R).time ≤ 4+p.k*(18+23*p.n+8*p.k+4) :=
  (tab_le p.d (tap_time z p)).trans (by rw [Strip.axis p.d p.δ])

end Flat

end
end FastLDMI.TS2
