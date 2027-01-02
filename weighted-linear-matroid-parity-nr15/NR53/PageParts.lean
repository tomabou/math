import NR53.PageBase
import NR53.BookParts

/-! The internal page is independent of the current test. The mathematical view uses a one-entry memory to state page-local properties. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Packing
open Matrix Finset
variable {F : Type} [Field F]
open Skew Skew.Hubs Skew.Fan Force Front
variable {x : Board} {U H : Type} {D : Skew.Family F (Fin x.n) U} {R : Hubs D H}
  {S : Set H} {i j : Fin x.n}
open Recovery Recovery.Book
variable {b : Bool}
open Recovery.Groups Recovery.Pins
variable {g : Grid F} {v : Mem ℤ} {l : Mem Pointer} {t : ℕ} {u : Bool}

section
variable [DecidableEq F]
namespace Ready
variable (h : Ready x R S)

include h

omit [DecidableEq F] in
theorem pure_live (j : Fin x.pure.1 × Bool) :
    x.live (h.endpoints j).val = true ∧ x.busy (h.endpoints j).val = false := by
  have e := h.pair_center j
  refine ⟨(h.live _).mpr (e.symm ▸ (h.lone j.1).1),?_⟩
  rw [← Bool.not_eq_true,h.busy,e,← h.busy,(h.lone _).2.1];decide

omit [DecidableEq F] in
theorem pure_slot (j : Fin x.pure.1 × Bool) :
    x.ids (h.endpoints j).val < x.start false := by
  obtain ⟨a,b⟩ := h.pure_live j
  exact x.headLow _ a (h.pure_col j) (by simp [Board.long,Board.actual,b])

omit [DecidableEq F] in
theorem bits : Bits (x.here g v u t l) R S h.fan h.endpoints := by
  constructor
  · rintro (_|_)
    · change (x.switches x.n).1 = 0 ∧ (x.booklets v u).used x.n = true
      rw [x.beyond _ le_rfl,Deck.used,x.fixedCard];exact ⟨rfl,rfl⟩
    · change (x.switches (x.n+1)).1 = 0 ∧ (x.booklets v u).used (x.n+1) = true
      rw [x.beyond _ (Nat.le_succ _),Deck.used,x.probeCard];exact ⟨rfl,rfl⟩
  · intro j
    obtain ⟨p,k⟩ := h.pure_live j
    change x.switches (h.endpoints j).val = _
    rw [Board.switches,tab_in _ _ (h.endpoints j).isLt,Board.chooseAt,p,k,
      h.owner,center_eq.mpr (h.pair_center j),← h.owner,h.pure_num]
    rfl
  · intro (j : Fin x.shared.1)
    change x.switches (x.pos j).val = _
    rw [Board.switches,tab_in _ _ (x.pos j).isLt,Board.chooseAt,
      (h.live _).mpr (h.solid j).1,(h.solid j).2,Board.pos,x.listed_shared.location]
    rfl
  · intro (i : Fin x.n) w
    change (x.switches i.val).1 = 0 ∧ (x.booklets v u).used i.val = false
    rw [Board.switches,tab_in _ _ i.isLt,Board.chooseAt,ite_eq_right (mt (h.live i).mp w),
      Deck.used,x.cardAt]
    exact ⟨rfl,rfl⟩

end Ready
end

/-! Both heavy tails have the same owner. Consecutive slots for these tails make the prescribed strip compression applicable. -/
namespace Ready
variable (h : Ready x R S)

include h
theorem lightSlot (j : Fin x.shared.1) (p : j.val < (x.strip false).1) :
    (x.panel g u).Low (h.fan.row j) (x.ids (h.fan.pos j).val) := by
  have eq : x.pos j = (x.listed_strip false).atId ⟨j.val,p⟩ := Fin.ext (x.lightPart j p)
  have e : x.late (x.pos j).val = false := by rw [eq];exact ((x.listed_strip false).hit _).2
  have a := x.headLow _ ((h.live _).mpr (h.solid j).1) rfl
    (by simp [Board.long,e])
  change x.ids (x.pos j).val < if x.row (x.pos j).val then x.start true else x.start false
  cases w : x.row (x.pos j).val <;> rw [w] at a <;> exact a

theorem lastSlot {j : Fin x.shared.1} (k : Fin (x.slice true b).1)
    (e : (x.pos j).val = (x.slice true b).2 k.val) :
    h.fan.row j = b ∧ x.ids (h.fan.pos j).val = x.start b + k.val ∧
      h.fan.side j = (⟨back x.hubs x.key,by
        have d : x.pos j = (x.listed_slice true b).atId k := Fin.ext e
        have z : x.late (x.pos j).val = true := by
          rw [d];exact ((x.listed_slice true b).hit k).2.1
        rw [← of_decide_eq_true (Bool.and_eq_true_iff.mp z).1]
        exact (h.ownerId j).isLt⟩,false) := by
  have d : x.pos j = (x.listed_slice true b).atId k := Fin.ext e
  have z : x.late (x.pos j).val = true ∧ x.row (x.pos j).val = b := by
    rw [d];exact ((x.listed_slice true b).hit k).2
  have c : x.owner (x.pos j).val = x.key := of_decide_eq_true (Bool.and_eq_true_iff.mp z.1).1
  have r : x.isHead (x.pos j).val = false := by simpa using (Bool.and_eq_true_iff.mp z.1).2
  refine ⟨z.2,?_,Prod.ext (Fin.ext ?_) r⟩
  · change x.ids (x.pos j).val = _
    rw [e,x.numbered]
  exact congrArg (back x.hubs) c

end Ready

/-! Gate entries use the two reserved slots. Every live coordinate has one slot in the correct side, with a scalar inverse. -/
section
variable {j₁ j₂ : Bool ⊕ Fin x.n}

section

def shade (x : Board) (u : Bool) : Bool ⊕ Fin x.n → Bool
  | .inl true => false
  | .inl false => u
  | .inr i => x.row i.val

def offset (x : Board) : Bool ⊕ Fin x.n → ℕ
  | .inl true => 0
  | .inl false => 1
  | .inr i => x.ids i.val

def delayed (x : Board) : Bool ⊕ Fin x.n → Bool
  | .inl _ => false
  | .inr i => x.long i.val

theorem direction_eq (i : Bool ⊕ Fin x.n) :
    direction (x.here g v u t l) i = shade x u i := by
  change (x.booklets v u).row (idAt i) = _
  rcases i with (_|_)|i
  · rw [idAt,Deck.row,x.fixedCard];rfl
  · rw [idAt,Deck.row,x.probeCard];rfl
  exact x.cards.row i

theorem slot_eq (i : Bool ⊕ Fin x.n) :
    slot (x.here g v u t l) i = offset x i := by
  change (x.booklets v u).num (idAt i) = _
  rcases i with (_|_)|i
  · rw [idAt,Deck.num,x.fixedCard];rfl
  · rw [idAt,Deck.num,x.probeCard];rfl
  exact x.cards.num i

namespace Ready
variable (h : Ready x R S)
include h

theorem coordinate (w : j₁ ∈ zone R S) (a : j₁ ≠ .inl true) (r : shade x u j₁ = b) :
    0 < offset x j₁ ∧ offset x j₁ < x.span b ∧
    x.oldAt b (offset x j₁) = idAt j₁ ∧
    (delayed x j₁ = false → offset x j₁ < x.start b) := by
  rcases j₁ with (_|_)|i
  · refine ⟨Nat.zero_lt_one,?_,x.firstSlot b,fun _ => ?_⟩ <;>
      simp only [offset,Board.span,Board.start] <;> omega
  · exact (a rfl).elim
  have p : x.live i.val = true := (h.live i).mpr w
  obtain ⟨z,e⟩ := x.address (i:=i) p r
  exact ⟨x.positive i,z,e,x.headLow i p r⟩

theorem sameOwner (d : delayed x j₁ = true) (e : delayed x j₂ = true) :
    ∃ i j : Fin x.n, j₁ = .inr i ∧ j₂ = .inr j ∧ R.ofAxis i = R.ofAxis j := by
  rcases j₁ with y|i
  · cases d
  rcases j₂ with y|j
  · cases e
  have a : x.owner i.val = x.key := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp d).2).1
  have b : x.owner j.val = x.key := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp e).2).1
  rw [h.owner] at a b
  exact ⟨i,j,rfl,rfl,center_eq.mp (Fin.ext (a.trans b.symm))⟩

end Ready

end

/-! Only contacts between different children and source values need be known. The heavy square is identically zero and is never read. -/
section

structure Contact (x : Board) {D : Skew.Family F (Fin x.n) U} (R : Hubs D H)
    (S : Set H) (g : Grid F) (u : Bool) : Prop where
  within : ∀ i j, R.ofAxis i = R.ofAxis j → R.ofAxis i ∈ S → D.B i j = 0
  zero : ∀ i ∈ zone R S, ∀ j ∈ zone R S, i ≠ Sum.inl true → j ≠ Sum.inl true →
    shade x u i = shade x u j → Force.build D.B D.c 0 i j = 0
  cell : ∀ i ∈ zone R S, ∀ j ∈ zone R S, i ≠ Sum.inl true → j ≠ Sum.inl true →
    shade x u i = true → shade x u j = false →
    delayed x i = false ∨ delayed x j = false →
    g (idAt i) (idAt j) = Force.build D.B D.c 0 i j

namespace Ready
variable (h : Ready x R S) (k : Contact x R S g u)
include h k

theorem entry (p : j₁ ∈ zone R S) (q : j₂ ∈ zone R S)
    (a : j₁ ≠ .inl true) (b : j₂ ≠ .inl true)
    (c : shade x u j₁ = true) (d : shade x u j₂ = false) :
    x.display g (offset x j₁) (offset x j₂) = Force.build D.B D.c 0 j₁ j₂ := by
  obtain ⟨_,r,f,v⟩ := h.coordinate p a c
  obtain ⟨_,s,e,w⟩ := h.coordinate q b d
  by_cases l : delayed x j₁ = false ∨ delayed x j₂ = false
  · rw [x.inside r s (l.imp v w),Board.localValue,f,e]
    exact k.cell _ p _ q a b c d l
  push Not at l
  obtain ⟨i,j,rfl,rfl,t⟩ := h.sameOwner (by simpa using l.1 : delayed x j₁ = true)
    (by simpa using l.2 : delayed x j₂ = true)
  have post (b : Bool) (i : Fin x.n) (d : delayed x (.inr i) = true) (c : x.row i.val = b) :
      x.start b ≤ x.ids i.val := by
    have z := Bool.and_eq_true_iff.mp d
    obtain ⟨j,rfl⟩ := (x.listed_slice true b).onto i ⟨z.1,z.2,c⟩
    exact (Nat.le_add_right _ j.val).trans_eq (x.numbered b j).symm
  exact (x.outside (post true i (by simpa using l.1) c) (post false j (by simpa using l.2) d)).trans
    (k.within i j t p).symm

theorem fields : Fields (x.here g v u t l) R S := by
  refine ⟨rfl,rfl,by change 0 < 2+_;omega,by change 0 < 2+_;omega,?_,?_,?_,?_,?_,?_⟩
  · exact slot_eq _
  · intro i w a
    erw [slot_eq]
    exact (h.coordinate (u:=u) w a rfl).1
  · intro i w a y
    erw [direction_eq] at y
    erw [slot_eq]
    have f := (h.coordinate w a y).2
    exact ⟨f.1,f.2.1⟩
  · intro i w a y
    erw [direction_eq] at y
    erw [slot_eq]
    have f := (h.coordinate w a y).2
    exact ⟨f.1,f.2.1⟩
  · intro i w j z a b e
    erw [direction_eq,direction_eq] at e
    exact k.zero i w j z a b e
  · intro i w j z a b c d
    erw [direction_eq] at c d
    erw [slot_eq,slot_eq]
    exact h.entry k w z a b c d

end Ready

end

end

/-! From the actual contact display and pre-event hub data, construct every page-local premise of the internal recovery step. -/
namespace Ready
variable (h : Ready x R S)

include h
theorem parts (k : Contact x R S g u) :
    Parts (x.here g v u t l) R S h.fan h.endpoints h.owners := by
  refine ⟨h.fields k,h.bits,h.scope,h.ends,h.separate,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,x.void g u⟩
  · intro j;exact direction_eq _
  · intro j;erw [slot_eq];exact h.record x.ids j
  · intro i b;erw [direction_eq,slot_eq]; exact ⟨h.pure_col _,h.pair_entry x.ids i b⟩
  · erw [direction_eq,slot_eq];rfl
  · erw [direction_eq,slot_eq]
    change 1 < if u then x.start true else x.start false
    cases u <;> simp [Board.start] <;> omega
  · intro j;erw [slot_eq];exact h.pure_slot j
  · intro j e;erw [slot_eq];exact h.lightSlot j e
  · intro i
    erw [slot_eq]
    have a := h.lastSlot (j:=(x.panel g u).lft i) (b:=true) i (x.rowPart i)
    exact ⟨a.1,a.2.1⟩
  · intro i
    erw [slot_eq]
    have a := h.lastSlot (j:=(x.panel g u).rgt i) (b:=false) i (x.colPart i)
    exact ⟨a.1,a.2.1⟩
  · intro i j
    have a := h.lastSlot (j:=(x.panel g u).lft i) (b:=true) i (x.rowPart i)
    have b := h.lastSlot (j:=(x.panel g u).lft j) (b:=true) j (x.rowPart j)
    exact a.2.2.trans b.2.2.symm
  · intro i j
    have a := h.lastSlot (j:=(x.panel g u).rgt i) (b:=false) i (x.colPart i)
    have b := h.lastSlot (j:=(x.panel g u).rgt j) (b:=false) j (x.colPart j)
    exact a.2.2.trans b.2.2.symm

end Ready

end NR53.Packing
