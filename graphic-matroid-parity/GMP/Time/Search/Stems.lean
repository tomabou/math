import GMP.Time.Search.Bisect

/-!
# The two pieces introduced by projection

If the shoulder differs from the fork then its two ports lead
separately to the fork and to the hole. Each port admits one hole.
-/

namespace GMP.Search.Parcel

open GMP.Cluster hiding Shape
open GMP.Search.Geometry
open GMP.Near (port)

def along (s : Store) (w e : ℕ) := port s w (choose s w e)
def across (s : Store) (w e : ℕ) := port s w (!choose s w e)

def ribs (s : Store) (w z v e : ℕ) : Duo :=
  if w = z then ((w,w),w,w) else ((along s w e,z),across s w e,v)

def residual (w z v : ℕ) := if w = z then v else 0

variable {s : Store} {N K H u v w z e f x : ℕ} {p : Shape}
  (l : GMP.Near.Physical s N K H)

structure Ports (s : Store) (K w a b z v : ℕ) : Prop where
  lvalid : Valid K a
  rvalid : Valid K b
  first : ancestor s w a
  second : ancestor s w b
  lower : a < w
  other : b < w
  lv : Valid K z
  rv : Valid K v
  zone : ancestor s a z
  void : ancestor s b v
  cover : ∀ x, owns s w x ↔ owns s a x ∨ owns s b x
  disjoint : ∀ x, owns s a x → ¬ owns s b x

variable {r t : ℕ} (h : Fork s K p e f z) (a : Projection s K p z w)

include l h a

theorem distinct_ports (ne : w ≠ z) :
    Ports s K w (along s w e) (across s w e) z p.2 := by
  obtain ⟨hv,wv,neq⟩ := a.hole l h ne
  have big := l.branch a.valid h.valid a.fork ne
  obtain ⟨portA,first,lt⟩ := l.port a.valid big (choose s w e)
  obtain ⟨portB,second,gt⟩ := l.port a.valid big (!choose s w e)
  have zone := aims l a.valid h.valid a.fork ne h.ownsLeft
  have void := aims l a.valid hv wv neq (l.start hv)
  have diff : choose s w (node s p.2).first ≠ choose s w e := by
    intro eq
    rw [eq] at void
    exact lt.ne (l.same portA a.valid (a.least _ portA zone (.inr ⟨hv,void⟩)) first)
  have turn : choose s w (node s p.2).first = !choose s w e := by
    cases c : choose s w e <;> cases d : choose s w (node s p.2).first <;> simp [c,d] at diff ⊢
  rw [turn] at void
  refine ⟨portA,portB,first,second,lt,gt,h.valid,hv,zone,void,?_,?_⟩
  · intro x
    unfold along across
    rw [l.direction a.valid big,l.direction a.valid big]
    cases choose s w e <;> cases decide (GMP.Near.middle s w ≤ x) <;> simp
  intro x u v
  have eq := ((l.direction a.valid big _).mp u).2
  have rev := ((l.direction a.valid big _).mp v).2
  have bad := eq.symm.trans rev
  cases c : choose s w e <;> simp [c] at bad

omit l h a in
theorem Ports.partition (q : Ports s K w r t z v) (x : ℕ) :
    bit s (r,z) x + bit s (t,v) x = bit s (w,v) x - bit s (z,0) x ∨
    owns s z x := by
  by_cases inside : owns s z x
  · exact .inr inside
  left
  rw [bit_zero.mpr (show ¬ region s (z,0) x from fun h => inside h.1),Nat.sub_zero]
  have cover : region s (w,v) x ↔ region s (r,z) x ∨ region s (t,v) x := by
    refine ⟨fun m => ?_,fun m => ?_⟩
    · exact ((q.cover _).mp m.1).imp (fun a => ⟨a,inside⟩) (fun a => ⟨a,m.2⟩)
    rcases m with i|i
    · exact ⟨q.first.owns i.1,fun k => q.disjoint _ i.1 (q.void.owns k)⟩
    exact ⟨q.second.owns i.1,i.2⟩
  by_cases one : region s (r,z) x
  · have no : ¬ region s (t,v) x := fun a => q.disjoint _ one.1 a.1
    rw [bit_one.mpr one,bit_zero.mpr no,bit_one.mpr (cover.mpr (.inl one))]
  rw [bit_zero.mpr one,zero_add]
  have iff : region s (t,v) x ↔ region s (w,v) x :=
    ⟨fun m => cover.mpr (.inr m),fun m => (cover.mp m).resolve_left one⟩
  classical
  rw [bit_if,bit_if,iff]

omit h a in
theorem Ports.sum (q : Ports s K w r t z v) (x : ℕ) :
    bit s (r,z) x + bit s (t,v) x + bit s (z,0) x = bit s (w,v) x := by
  by_cases inside : owns s z x
  · have left : ¬ region s (r,z) x := fun m => m.2 inside
    have no := q.disjoint _ (q.zone.owns inside)
    have right : ¬ region s (t,v) x := fun m => no m.1
    have above : region s (w,v) x :=
      ⟨q.first.owns (q.zone.owns inside),fun m => no (q.void.owns m)⟩
    rw [bit_zero.mpr left,bit_zero.mpr right,bit_one.mpr ((full l _ _).mpr inside),bit_one.mpr above]
  rw [(q.partition _).resolve_right inside,bit_zero.mpr (mt (full l _ _).mp inside)]
  simp

theorem ribs_sum (x : ℕ) :
    let b := ribs s w z p.2 e
    bit s b.1 x + bit s b.2 x + bit s (z,residual w z p.2) x = bit s (w,p.2) x := by
  by_cases eq : w = z
  · simp [ribs,residual,eq,bit_null]
  simp only [ribs,residual,ite_eq_right eq]
  exact (distinct_ports l h a eq).sum l _

omit l in
theorem center_good :
    underneath s K z (residual w z p.2) ∧ z ≠ residual w z p.2 := by
  by_cases eq : w = z
  · rw [residual,ite_eq_left eq]
    exact ⟨eq ▸ a.bottom,fun eq' => h.left.2 (eq' ▸ h.ownsLeft)⟩
  rw [residual,ite_eq_right eq]
  exact ⟨.inl rfl,Nat.ne_of_gt h.valid.1⟩

end GMP.Search.Parcel

