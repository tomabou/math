import GMP.Tour.Transition

/-!
# Classes for the parity reduction

A predecessor lookup returns the unique positive-length tile that
contains a rank. The origin and image intervals of that tile contain
the same tokens. This realizes the two-sided condition of Piece.
-/

namespace GMP.Tour

open GMP.Cost GMP.Reduction.ArrayCode

def tileAt (p : Table) (bits x : ℕ) :=
  Cost.bind (size p) fun n => Seek.index (originAt p) n bits x

theorem checkedTileAt {E F : Type} [Field F] [DecidableEq F]
    {p : E → Table} {bits x : E → ℕ} (hp : View F p)
    (hb : View F bits) (hx : View F x) :
    Checked F (fun z => keep z (tileAt (p z) (bits z) (x z))) := by
  unfold tileAt
  apply letKeep
  · exact .size hp
  have work := Seek.checkedIndex (E := E × ℕ) (readOrigin.focus (.comp (.fst .arg) hp))
    (.snd .arg) (.comp (.fst .arg) hb) (.comp (.fst .arg) hx)
  exact checkedKeepMove work .fst

variable {L bits i j x y u v : ℕ} {p : Table} {a : Atlas} {f g r s : ℕ → ℕ}

def InTile (p : Table) (x i : ℕ) :=
  i < p.size ∧ between (start p i) (len p i) x

namespace Translates

theorem right (h : Translates L f p) (hi : i < p.size) :
    start p i + len p i = limit L p i := by
  rw [h.lengths _ hi,Nat.add_sub_of_le (h.lim hi).1]

theorem cell (h : Translates L f p) (size : p.size ≤ 2^bits) (hx : x < L) :
    let z := tileAt p bits x
    InTile p x z.1 ∧ z.2 ≤ 4+12*bits := by
  let q := Seek.index (originAt p) p.size bits x
  obtain ⟨hi,lo,up,cost⟩ := Seek.index_spec (key := originAt p) (q := x) (c := 2)
    h.nonempty size (by simp [originAt_eq,h.origin]) (fun _ _ => le_rfl)
  change q.1 < p.size at hi
  change start p q.1 ≤ x at lo
  change q.1+1 < p.size → x < start p (q.1+1) at up
  change q.2 ≤ _ at cost
  refine ⟨⟨hi,lo,?_⟩,?_⟩
  · change x < start p q.1 + len p q.1
    rw [h.right hi,limit]
    split
    · exact up (by assumption)
    exact hx
  change 1+q.2+1 ≤ _
  omega

theorem monotone (h : Translates L f p) (size : p.size ≤ 2^bits)
    (le : x ≤ y) (hy : y < L) : (tileAt p bits x).1 ≤ (tileAt p bits y).1 := by
  obtain ⟨⟨ix,lo,_⟩,_⟩ := h.cell size (le.trans_lt hy)
  obtain ⟨⟨_,_,up⟩,_⟩ := h.cell size hy
  by_contra bad
  have lt : (tileAt p bits y).1+1 ≤ (tileAt p bits x).1 := by omega
  have small := lt.trans_lt ix
  have ord := h.sorted _ _ lt ix
  rw [h.right (by omega),limit,ite_eq_left small] at up
  omega

end Translates

theorem Movement.both (h : Movement L f g a) (hi : i < a.1.size) (hx : x < L)
    (hit : between (start a.1 i) (len a.1 i) x ∨
      between (target a.1 i) (len a.1 i) (f x)) :
    f x + start a.1 i = x + target a.1 i := by
  rcases hit with ⟨lo,up⟩|⟨lo,up⟩
  · rw [h.forward.right hi] at up
    rw [h.forward.translate hi lo up]
    omega
  let old := start a.1 i + (f x - target a.1 i)
  have left : start a.1 i ≤ old := Nat.le_add_right _ _
  have stop : old < limit L a.1 i := by rw [← h.forward.right hi]; unfold old; omega
  have cross : f old = f x := by
    rw [h.forward.translate hi left stop]
    unfold old
    omega
  have eq := congrArg g cross
  rw [h.perm.left old (stop.trans_le (h.forward.lim hi).2),h.perm.left _ hx] at eq
  unfold old at eq
  omega

theorem Maps.together (m : Maps L r s a) (bounds : ∀ t < L, r t < L)
    (hu : u < L) (hv : v < L) (left : InTile a.1 (r u) i) (right : InTile a.1 (r v) i) :
    Together r s (fun x => x < L) u v := by
  obtain ⟨f,g,h,eq⟩ := m
  refine ⟨hu,hv,⟨start a.1 i,target a.1 i,len a.1 i,?_⟩,left.2,right.2⟩
  intro t ht hit
  rw [eq _ ht] at hit ⊢
  exact h.both left.1 (bounds t ht) hit

theorem Maps.same_tile (m : Maps L r s a) (bounds : ∀ t < L, r t < L)
    (size : a.1.size ≤ 2^bits) (hu : u < L) (hv : v < L)
    (eq : (tileAt a.1 bits (r u)).1 = (tileAt a.1 bits (r v)).1) :
    Together r s (fun x => x < L) u v := by
  obtain ⟨f,g,h,rel⟩ := m
  have l := (h.forward.cell size (bounds u hu)).1
  have k := (h.forward.cell size (bounds v hv)).1
  rw [eq] at l
  exact Maps.together ⟨f,g,h,rel⟩ bounds hu hv l k

end GMP.Tour
