import NR53.Deck

/-! Index every candidate by its unique position in its own slot's expansion. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Finset Substitute
variable {F : Type} [Field F]
namespace Deck
variable {x : Deck} {b : Bool} {i k j u : ℕ}

def address (x : Deck) (b : Bool) (j i : ℕ) := x.n b + Concat.idAt (x.len b) j i

theorem record (a : j < x.n b) (d : i < x.len b j) :
    x.n b ≤ x.address b j i ∧ x.address b j i < x.t b ∧
    x.slot b (x.address b j i) = j ∧
    x.pos b (x.address b j i) = (x.groups b j).2 i := by
  have g : x.n b ≤ x.address b j i := Nat.le_add_right _ _
  refine ⟨g,?_,?_⟩
  · rw [address,t,serial]
    exact Nat.add_lt_add_left (Concat.before a d) _
  have r : (x.records b).2 (Concat.idAt (x.len b) j i) = (j,(x.groups b j).2 i) :=
    Concat.entry _ _ a d
  simp only [slot,pos,ite_eq_right (not_lt_of_ge g)]
  simp [address,r]

theorem representation (g : x.n b ≤ k) (h : k < x.t b) :
    ∃ i < x.len b (x.slot b k), x.slot b k < x.n b ∧
      x.pos b k = (x.groups b (x.slot b k)).2 i ∧ x.address b (x.slot b k) i = k := by
  have t : k-x.n b < Concat.width (x.len b) (x.n b) := by
    rw [← serial]; unfold Deck.t at h; omega
  obtain ⟨a,d,j,r,e⟩ := Concat.onto t
  have y : x.address b a j = k := by unfold address; omega
  obtain ⟨_,_,p,q⟩ := record d r
  rw [y] at p q
  rw [p]
  exact ⟨j,r,d,q,y⟩

theorem read_tail (g : x.n b ≤ k) (h : k < x.t b) :
    x.slot b k < x.n b ∧ x.pos b k < x.1 ∧
    x.fits (x.atSlot b (x.slot b k)) (x.pos b k) = true := by
  obtain ⟨i,r,d,e,_⟩ := representation g h
  rw [e]
  exact ⟨d,(group_ok d).valid _ r⟩

theorem unique_tail (g : x.n b ≤ k) (h : k < x.t b)
    (l : x.n b ≤ u) (r : u < x.t b) (a : x.slot b k = x.slot b u)
    (e : x.pos b k = x.pos b u) : k = u := by
  obtain ⟨i,p,d,v,t⟩ := representation g h
  obtain ⟨j,q,_,w,s⟩ := representation l r
  rw [← a] at q w s
  have z := (group_ok d).inject _ p _ q (v.symm.trans (e.trans w))
  exact t.symm.trans ((congrArg _ z).trans s)

theorem in_tail (a : j < x.n b) (d : i < x.1) (g : x.fits (x.atSlot b j) i = true) :
    ∃ k, x.n b ≤ k ∧ k < x.t b ∧ x.slot b k = j ∧ x.pos b k = i := by
  obtain ⟨u,t,h⟩ := (group_ok a).all i d g
  obtain ⟨s,e,f,l⟩ := record (x:=x) (b:=b) a (i:=u) t
  exact ⟨_,s,e,f,l.trans h⟩

/-! Candidate addressing after the array writes, with exact descriptions of all real slots. -/
section

theorem head_slot (d : k < x.n b) : x.slot b k = k := ite_eq_left d
theorem head_pos (d : k < x.n b) : x.pos b k = x.atSlot b k := ite_eq_left d

theorem valid (d : k < x.t b) : x.slot b k < x.n b := by
  by_cases a : k < x.n b
  · rwa [head_slot a]
  exact (read_tail (le_of_not_gt a) d).1

theorem address_ok (d : k < x.t b) : x.pos b k < x.1 ∧ x.row (x.pos b k) = b := by
  by_cases a : k < x.n b
  · rw [head_pos a]; exact ⟨(taken a).1,(taken a).2.2⟩
  obtain ⟨g,t,q⟩ := read_tail (le_of_not_gt a) d
  exact ⟨t,(fits_iff.mp q).2.2.1.symm.trans (taken g).2.2⟩

theorem owner_at (d : k < x.t b) : x.owner (x.atSlot b (x.slot b k)) = x.owner (x.pos b k) := by
  by_cases a : k < x.n b
  · rw [head_slot a,head_pos a]
  exact (fits_iff.mp (read_tail (le_of_not_gt a) d).2.2).2.2.2.1

variable (F)

theorem o (d : k < x.t b) : (x.pool b F).o k = x.slot b k := tab_in _ _ d
theorem position (d : k < x.t b) : (x.pool b F).pos k = x.pos b k := tab_in _ _ d
theorem allowed (d : j < x.n b) : (x.pool b F).active j = x.active b j := tab_in _ _ d
theorem empty (d : j < x.n b) : (x.pool b F).free j = x.free b j := tab_in _ _ d
theorem start (d : k < x.t b) :
    (x.pool b F).start k = if x.first b k then 1 else 0 := tab_in (0:F) (fun i => if x.first b i then 1 else 0) d

theorem in_bounds (d : k < x.t b) : (x.pool b F).o k < x.n b := (o F d).trans_lt (valid d)
theorem wide (x : Deck) (b : Bool) : x.n b ≤ (x.pool b F).t := Nat.le_add_right _ _

theorem real (d : k < x.t b) :
    (x.pool b F).real j k ↔ x.n b ≤ k ∧ x.slot b k = j := by
  rw [Pool.real,o F d];rfl

theorem origin (d : k < x.t b) (h : (x.pool b F).real j k) :
    x.fits (x.atSlot b j) (x.pos b k) = true := by
  obtain ⟨a,rfl⟩ := (real F d).mp h
  exact (read_tail a d).2.2

end

/-! A direction can belong to only one selected variable. This pays for the full candidate lists even when no compression basis is retained. -/
def Distinct (x : Deck) : Prop :=
  ∀ i < x.1, ∀ j < x.1, x.used i = true → x.used j = true →
    x.flex i = true → x.flex j = true → x.owner i = x.owner j → i = j

theorem Distinct.unique (r : x.Distinct) (s : x.n b ≤ k) (d : k < x.t b)
    (a : x.n b ≤ u) (c : u < x.t b) (m : x.pos b k = x.pos b u) : k = u := by
  obtain ⟨h,_,t⟩ := read_tail s d
  obtain ⟨g,_,y⟩ := read_tail a c
  apply unique_tail s d a c _ m
  have w := taken h
  have z := taken g
  have e := r _ w.1 _ z.1 w.2.1 z.2.1 (fits_iff.mp t).1 (fits_iff.mp y).1
    ((owner_at d).trans ((congrArg x.owner m).trans (owner_at c).symm))
  exact (enumerate_spec (x.take b) x.1).inject _ h _ g e

theorem Distinct.count (r : x.Distinct) {S : Finset ℕ}
    (a : ∀ k, x.n b ≤ k → k < x.t b → x.pos b k ∈ S) :
    x.t b ≤ S.card + x.n b := by
  let g := fun i : Fin (x.tail b) => x.n b + i.val
  have l (i : Fin (x.tail b)) : x.n b ≤ g i := Nat.le_add_right _ _
  have d (i : Fin (x.tail b)) : g i < x.t b := Nat.add_lt_add_left i.isLt _
  let f := fun i : Fin (x.tail b) => (⟨x.pos b (g i),a _ (l i) (d i)⟩ : ↥S)
  have h : Function.Injective f := by
    intro i j e
    have u := r.unique (l i) (d i) (l j) (d j) (congrArg Subtype.val e)
    exact Fin.ext (Nat.add_left_cancel u)
  have c := Fintype.card_le_of_injective f h
  rw [Fintype.card_fin,Fintype.card_coe] at c
  unfold t; omega

theorem Distinct.size (r : x.Distinct) (b : Bool) : x.t b ≤ x.1 + x.n b := by
  simpa using r.count (b:=b) (S:=range x.1)
    (fun k _ d => mem_range.mpr (address_ok d).1)

end Deck

end NR53.Recovery
