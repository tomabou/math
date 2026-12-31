import NR53.Constellation
import NR53.Saturation

/-! One step issues a direction, combines its contacts, then fires
its signal. Old equalities of occupied groups survive both operations. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical

section
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {M : Table F H I} {L : Posted F I} {i j : I} {k l : H} {n : ℕ}

structure Clear (E : R.Resolution) (M : Table F H I) (L : Posted F I) (n : ℕ) :
    Prop extends Ledger E M L where
  past : ∀ k, (M k).time < n
  linked : ∀ i, L.used i → ∀ j, L.sees D i j → M (R.ofAxis i) = M (R.ofAxis j)
  free : ∀ i, ¬(M (R.ofAxis i)).live → D.c i = 0 ∧
    ∀ j, L.used j → (D.B *ᵥ L.v j) i = 0

structure State (F H I : Type) where
  rooms : Table F H I
  list : Posted F I

def State.OK (s : State F H I) (E : R.Resolution) (n : ℕ) :=
  Clear E s.rooms s.list n

def startAt (R : Hubs D H) (p : H → I) : State F H I :=
  ⟨R.fire R.blank D.c p 1,Posted.nil⟩

def contact (D : Family F I U) (L : Posted F I) (i : I) := D.B *ᵥ L.v i

def advance (R : Hubs D H) (M : Table F H I) (L : Posted F I)
    (n : ℕ) (i : I) (k : H) (p : H → I) : State F H I :=
  let J := L.add i (R.ray M i)
  ⟨R.fire (R.weld M J i k) (contact D J i) p n,J⟩

namespace Clear
variable {p : H → I} (b : Clear E M L n)

theorem start (E : R.Resolution) (h : R.Picks D.c p) : (R.startAt p).OK E 2 := by
  have a : ∀ k, (R.blank k).time < 1 := fun _ => Nat.zero_lt_one
  refine ⟨(Ledger.initial E).ignition a (source _ _) h,
    fun k => Nat.lt_succ_of_le (Board.fire_le a _),fun _ m => False.elim m,?_⟩
  intro i u
  refine ⟨?_,fun _ v => False.elim v⟩
  by_contra e
  exact u (Board.hit_live Nat.zero_lt_one ⟨i,rfl,e⟩)

include b

theorem close (a : ∀ i, R.permits M i → L.used i) : Sealed E M L := by
  refine ⟨b.toLedger,a,?_,b.free⟩
  intro i u j v d
  by_contra h
  exact d (b.linked i u j ⟨v,by rw [D.form.skew]; exact neg_ne_zero.mpr h⟩)

theorem weld_link (q : ¬L.used i) (x : I → F) (k : H)
    (l : I) (u : (L.add i x).used l) (j : I) (v : (L.add i x).sees D l j) :
    R.weld M (L.add i x) i k (R.ofAxis l) = R.weld M (L.add i x) i k (R.ofAxis j) := by
  rcases u with rfl|a
  · exact b.board.weld_hit v _
  rcases v with ⟨w,y⟩
  rcases w with rfl|z
  · symm
    apply b.board.weld_hit
    exact ⟨Or.inr a,by rw [D.form.skew]; exact neg_ne_zero.mpr y⟩
  · rw [L.same q z,L.same q a] at y
    exact weld_congr (b.linked l a j ⟨z,y⟩) _

theorem success (h : R.permits M i) (q : ¬L.used i)
    (u : R.Keeps M (L.add i (R.ray M i)) i k)
    (v : R.Picks (contact D (L.add i (R.ray M i)) i) p) :
    (R.advance M L n i k p).OK E (n+1) := by
  let J := L.add i (R.ray M i)
  let N := R.weld M J i k
  let r := contact D J i
  have w : J.used i := Or.inl rfl
  have d : Ledger E M J := b.toLedger.next h q
  have g : Ledger E N J := d.welded w u
  have t (l) : (N l).live ↔ (M l).live := by
    unfold N weld
    split
    next e => exact (d.possible w u e).live l
    · rfl
  have past (l) : (N l).time < n := by
    unfold N weld
    split
    next e => exact lt_of_le_of_lt ((d.possible w u e).le l) (b.past _)
    · exact b.past _
  have f : Signal E N r := signal (g.permits i w).1 (g.located w) (g.space i w)
  refine ⟨g.ignition past f v,fun l => Nat.lt_succ_of_le (Board.fire_le past l),?_,?_⟩
  · intro l a j y
    change R.fire N r p n (R.ofAxis l) = R.fire N r p n (R.ofAxis j)
    rw [Board.stays (g.permits _ a).1,Board.stays (g.permits _ y.1).1]
    exact b.weld_link q _ k _ a _ y
  · intro j e
    change ¬(R.fire N r p n (R.ofAxis j)).live at e
    have m : ¬ (N (R.ofAxis j)).live := fun a => e (by rwa [Board.stays a])
    have a := b.free j (mt (t _).mpr m)
    refine ⟨a.1,?_⟩
    intro l z
    change (D.B *ᵥ J.v l) j = 0
    rcases z with rfl|z
    · by_contra y
      exact e (Board.hit_live (Nat.zero_le _ |>.trans_lt (b.past (R.ofAxis j))) ⟨j,rfl,y⟩)
    · unfold J
      rw [L.same q z]
      exact a.2 _ z

end Clear

end

/-! The sparse correction preserves the side of the leading axis.
Hence a contact is found by inspecting the opposite side alone. -/
section
variable {F I U H C : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {M : Table F H I} {L : Posted F I} {i j : I} {k : H} {n : ℕ}
  {γ : I → C} {σ : C → C} {q : C} {p : H → I} {x z : I → F}

def MonoRow (γ : I → C) (q : C) (x : I → F) := ∀ i, x i ≠ 0 → γ i = q

omit [DecidableEq I] in
theorem MonoRow.cross {r : C} (a : MonoRow γ q x) (b : MonoRow γ r z)
    (m : x ⬝ᵥ z ≠ 0) : q = r := by
  by_contra e
  apply m
  apply sum_eq_zero
  intro i _
  by_cases p : x i = 0
  · rw [p,zero_mul]
  by_cases h : z i = 0
  · rw [h,mul_zero]
  exact (e ((a i p).symm.trans (b i h))).elim

omit [DecidableEq I] [Fintype U] in
theorem MonoRow.through (a : MonoRow γ q x) (g : Graded D.B γ σ)
    (e : Function.Involutive σ) : MonoRow γ (σ q) (D.B *ᵥ x) := by
  intro i h
  have b : MonoRow γ (σ (γ i)) (D.B i) := g i
  exact (e _).symm.trans (congrArg σ (b.cross a h))

structure Colored (γ : I → C) (M : Table F H I) (L : Posted F I) : Prop where
  entry : ∀ k, MonoRow γ (γ (M k).pin) (M k).entry
  posted : ∀ i, L.used i → MonoRow γ (γ i) (L.v i)

namespace Colored
variable (c : Colored γ M L)
include c

omit [Fintype U] in
theorem direction (R : Hubs D H) (i : I) : MonoRow γ (γ i) (R.ray M i) := by
  intro j h
  by_cases e : j = i
  · rw [e]
  by_cases t : j = (M (R.ofAxis i)).pin
  · rw [t]
    refine (c.entry _ i ?_).symm
    intro m
    exact h (by simp [ray,Cell.fix,m,axis,e])
  · exact False.elim (h (by simp [ray,Cell.fix,axis,e,t]))

omit [Fintype U] in
theorem extend (R : Hubs D H) (i : I) :
    Colored γ M (L.add i (R.ray M i)) := by
  refine ⟨c.entry,?_⟩
  intro j h
  by_cases m : j = i
  · subst j; rw [Posted.fresh]; exact c.direction _ _
  · have u : L.used j := Or.resolve_left h m
    simpa [Posted.add,Function.update_of_ne m] using c.posted j u

omit [Fintype U] in
theorem weld_at (R : Hubs D H) (i : I) (k : H) : Colored γ (R.weld M L i k) L := by
  refine ⟨fun l => ?_,c.posted⟩
  unfold weld
  split
  · rw [merge]; split
    · exact c.entry k
    · exact c.entry l
  · exact c.entry l

omit [Fintype U] in
theorem burn (h : MonoRow γ q x) (r : R.Picks x p) (n : ℕ) :
    Colored γ (R.fire M x p n) L := by
  refine ⟨fun k => ?_,c.posted⟩
  rw [fire]; split
  next a =>
    change MonoRow γ (γ (p k)) x
    rwa [h _ (r.hit _ a.2)]
  · exact c.entry k

omit [DecidableEq I] [Fintype U] in
theorem opposite (m : L.used i) (a : L.sees D i j)
    (g : Graded D.B γ σ) (e : Function.Involutive σ) : γ j = σ (γ i) :=
  (c.posted _ a.1).cross ((c.posted _ m).through g e) a.2

end Colored

end

end NR53.Skew.Hubs
