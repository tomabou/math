import GMP.Time.Search.Bands

/-!
# Bisecting a region at its upper cluster

When a hole exists the first rank of that hole identifies its
unique child. The opposite child is taken in full.
-/

namespace GMP.Search.Parcel

open GMP.Cluster hiding Shape
open GMP.Search.Geometry
open GMP.Near (port middle)

abbrev Duo := Shape × Shape

def choose (s : Store) (u x : ℕ) := decide (middle s u ≤ x)

def clip (s : Store) (u v : ℕ) (b : Bool) : Shape :=
  (port s u b, if choose s u (node s v).first = b then v else 0)

def split (s : Store) (N u v : ℕ) : Duo :=
  if N < u then (clip s u v false,clip s u v true)
  else ((u,0),u,u)

variable {s : Store} {N K H u v w z e f x : ℕ} {p a b : Shape}
  (l : GMP.Near.Physical s N K H)
include l

theorem aims (hi : Valid K u) (hv : Valid K v) (anc : ancestor s u v) (ne : u ≠ v)
    (mem : owns s v e) :
    ancestor s (port s u (choose s u e)) v := by
  have big := l.branch hi hv anc ne
  rcases l.either hi hv anc ne with left|right
  · have dir := ((l.direction hi big false).mp (left.owns mem)).2
    rw [choose,dir]
    exact left
  have dir := ((l.direction hi big true).mp (right.owns mem)).2
  rw [choose,dir]
  exact right

theorem clip_good (hi : Valid K u) (below : underneath s K u v) (ne : u ≠ v)
    (big : N < u) (b : Bool) : Good s K (clip s u v b) := by
  refine ⟨(l.port hi big _).1,?_⟩
  unfold clip
  split
  next h =>
    rcases below with rfl|⟨hv,anc⟩
    · exact .inl rfl
    exact .inr ⟨hv,h ▸ aims l hi hv anc ne (l.start hv)⟩
  exact .inl rfl

theorem clip_iff (hi : Valid K u) (below : underneath s K u v) (ne : u ≠ v)
    (big : N < u) (b : Bool) (x : ℕ) :
    region s (clip s u v b) x ↔ region s (u,v) x ∧ choose s u x = b := by
  simp only [clip,region,minus,l.direction hi big b]
  by_cases equal : choose s u (node s v).first = b
  · rw [ite_eq_left equal]
    exact and_right_comm
  rw [ite_eq_right equal]
  refine ⟨fun first => ⟨⟨first.1.1,?_⟩,first.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,owns_zero l.toLayout _⟩⟩
  intro mem
  rcases below with rfl|⟨hv,anc⟩
  · exact owns_zero l.toLayout _ mem
  have child := aims l hi hv anc ne (l.start hv)
  have eq := ((l.direction hi big _).mp (child.owns mem)).2
  exact equal (eq.symm.trans first.1.2)

theorem split_sum (hi : Valid K u) (below : underneath s K u v) (ne : u ≠ v) (x : ℕ) :
    let a := split s N u v
    bit s a.1 x + bit s a.2 x = bit s (u,v) x := by
  by_cases big : N < u
  · simp only [split,big,ite_true]
    apply bit_sum
    · intro y
      rw [clip_iff l hi below ne big,clip_iff l hi below ne big]
      cases choose s u y <;> simp
    intro y
    rw [clip_iff l hi below ne big,clip_iff l hi below ne big]
    intro a b
    exact Bool.false_ne_true (a.2.symm.trans b.2)
  have zero := below.resolve_right (fun h => big (l.branch hi h.1 h.2 ne))
  simp [split,big,bit_null,zero]

theorem clip_deeper (g : Good s K p) (hi : Valid K u) (anc : ancestor s p.1 u)
    (below : underneath s K u v) (ne : u ≠ v) (big : N < u) (b : Bool) :
    height s H p < height s H (clip s u v b) := by
  obtain ⟨hc,inU,lt⟩ := l.port hi big b
  apply descends l g (clip_good l hi below ne big b) (anc.trans inU)
  intro eq
  change p.1 = port s u b at eq
  exact lt.ne (l.same hc hi (eq ▸ anc) inU)

end GMP.Search.Parcel

