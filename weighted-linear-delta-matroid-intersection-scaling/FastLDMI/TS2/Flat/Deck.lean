import FastLDMI.TS2.Flat.Ask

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

def cards (L : List (Line V K)) := (L.map Prod.snd).flatten

theorem cards_cons (E : Engine V K) (R : List (List V)) (L : List (Line V K)) :
    cards ((E,R)::L) = R ++ cards L := rfl

structure Deck (h : V → V) (B : Matrix V V K) (s : Finset V) (f : V → K)
    (l : ℕ) (L : List (Line V K)) : Prop where
  count : (cards L).length+L.length ≤ s.card
  legal : ∀ Z ∈ cards L, Z.Nodup ∧ Packet h s Z.toFinset
  answer : ∀ r, Route.Answer h B s f r (ask L r).val.toFinset
  used : ∀ r, (ask L r).val ≠ [] → (ask L r).val ∈ cards L
  fee : ∀ r, (ask L r).time ≤ 3+(l+50)*s.card

theorem Deck.empty (z : View h B s f [] u) (l : ℕ) :
    Deck h B s f l [] :=
  ⟨Nat.zero_le _,by simp [cards],fun r => .inl ⟨rfl,z.last _⟩,
    fun _ e => (e rfl).elim,fun r => Nat.le_add_right _ _⟩

theorem Deck.nodup (z : Deck h B t f l L) (r : V → K) : (ask L r).val.Nodup := by
  by_cases n : (ask L r).val = []
  · rw [n];exact .nil
  exact (z.legal _ (z.used _ n)).1

theorem Deck.miss (z : Deck h B t f l L) (r : V → K) :
    hit h B t f r ↔ ∃ Z ∈ cards L, KernelTest B Z.toFinset f r := by
  constructor
  · intro a
    rcases z.answer r with b|b
    · exact (b.2 a).elim
    refine ⟨_,z.used r ?_,b.1.2⟩
    intro e
    have i := b.1.1.nonempty
    simp [e] at i
  rintro ⟨Z,j,y⟩
  have v := (z.legal Z j).2
  exact ⟨_,v.sub,v.whole,y⟩

structure Ready (F : Book V K n) (T : List V) (H : Fin n → List V) : Prop where
  nodup : ∀ i, (H i).Nodup
  pick : ∀ i, (H i).toFinset = F.pick i ∪ T.toFinset

end Flat

end
end FastLDMI.TS2
