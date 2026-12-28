import GMP.Execution.Records

/-!
# Tuple operations as finite syntax

Views select data for observation. Transfers move ownership into a
new working tuple. Neither type contains a function parameter. A
literal or the result of a duplicating operation must have a static
scalar format. The realizations below take place entirely in proofs.
-/

namespace GMP.Execution

open GMP.Cost ScalarTrace

variable {F W X Y Z : Type}

inductive ReadView (F : Type) : Type → Type → Type 1
  | arg {X : Type} : ReadView F X X
  | lit {X Y : Type} : Format F false Y → Y → ReadView F X Y
  | fst {X Y Z : Type} : ReadView F X (Y × Z) → ReadView F X Y
  | snd {X Y Z : Type} : ReadView F X (Y × Z) → ReadView F X Z
  | pair {X Y Z : Type} : ReadView F X Y → ReadView F X Z → ReadView F X (Y × Z)
  | comp {X Y Z : Type} : ReadView F X Y → ReadView F Y Z → ReadView F X Z

def ReadView.run {X Y : Type} : ReadView F X Y → X → Y
  | .arg, x => x
  | .lit _ y, _ => y
  | .fst p, x => (p.run x).1
  | .snd p, x => (p.run x).2
  | .pair p q, x => (p.run x,q.run x)
  | .comp p q, x => q.run (p.run x)

theorem ReadView.valid (v : ReadView F X Y) : View F v.run := by
  induction v with
  | arg => exact .arg
  | lit a y => exact .lit a.scalar y
  | fst _ h => exact .fst h
  | snd _ h => exact .snd h
  | pair _ _ p q => exact .pair p q
  | comp u v p q => exact .comp (p := u.run) (q := v.run) p q

theorem ReadView.realize {p : X → Y} (h : View F p) :
    ∃ r : ReadView F X Y, r.run = p := by
  induction h with
  | arg => exact ⟨.arg,rfl⟩
  | lit a y =>
    obtain ⟨u⟩ := readable a false
    exact ⟨.lit u y,rfl⟩
  | fst _ k =>
    obtain ⟨u,rfl⟩ := k
    exact ⟨.fst u,rfl⟩
  | snd _ k =>
    obtain ⟨u,rfl⟩ := k
    exact ⟨.snd u,rfl⟩
  | pair _ _ l t =>
    obtain ⟨u,rfl⟩ := l
    obtain ⟨v,rfl⟩ := t
    exact ⟨.pair u v,rfl⟩
  | comp _ _ l t =>
    obtain ⟨u,rfl⟩ := l
    obtain ⟨v,rfl⟩ := t
    exact ⟨.comp u v,rfl⟩

inductive Transfer (F : Type) : Type → Type → Type 1
  | arg {X : Type} : Transfer F X X
  | save {X Y : Type} : Format F false Y → ReadView F X Y → Transfer F X (X × Y)
  | take {X Y : Type} : Format F false Y → ReadView F X Y → Transfer F X Y
  | fst {X Y : Type} : Transfer F (X × Y) X
  | snd {X Y : Type} : Transfer F (X × Y) Y
  | swap {X Y : Type} : Transfer F (X × Y) (Y × X)
  | assoc {X Y Z : Type} : Transfer F ((X × Y) × Z) (X × Y × Z)
  | unassoc {X Y Z : Type} : Transfer F (X × Y × Z) ((X × Y) × Z)
  | split {X Y Z W : Type} : Transfer F X Y → Transfer F Z W → Transfer F (X × Z) (Y × W)
  | comp {X Y Z : Type} : Transfer F X Y → Transfer F Y Z → Transfer F X Z

def Transfer.run {X Y : Type} : Transfer F X Y → X → Y
  | .arg, x => x
  | .save _ v, x => (x,v.run x)
  | .take _ v, x => v.run x
  | .fst, x => x.1
  | .snd, x => x.2
  | .swap, x => (x.2,x.1)
  | .assoc, x => (x.1.1,x.1.2,x.2)
  | .unassoc, x => ((x.1,x.2.1),x.2.2)
  | .split p q, x => (p.run x.1,q.run x.2)
  | .comp p q, x => q.run (p.run x)

theorem Transfer.valid (v : Transfer F X Y) : Move F v.run := by
  induction v with
  | arg => exact .arg
  | save a r => exact .save a.scalar r.valid
  | take a r => exact .take a.scalar r.valid
  | fst => exact .fst
  | snd => exact .snd
  | swap => exact .swap
  | assoc => exact .assoc
  | unassoc => exact .unassoc
  | split _ _ p q => exact .split p q
  | comp u v p q => exact .comp (p := u.run) (q := v.run) p q

theorem Transfer.realize {p : X → Y} (h : Move F p) :
    ∃ r : Transfer F X Y, r.run = p := by
  induction h with
  | arg => exact ⟨.arg,rfl⟩
  | save a h =>
    obtain ⟨u⟩ := readable a false
    obtain ⟨v,rfl⟩ := ReadView.realize h
    exact ⟨.save u v,rfl⟩
  | take a h =>
    obtain ⟨u⟩ := readable a false
    obtain ⟨v,rfl⟩ := ReadView.realize h
    exact ⟨.take u v,rfl⟩
  | fst => exact ⟨.fst,rfl⟩
  | snd => exact ⟨.snd,rfl⟩
  | swap => exact ⟨.swap,rfl⟩
  | assoc => exact ⟨.assoc,rfl⟩
  | unassoc => exact ⟨.unassoc,rfl⟩
  | split _ _ l t =>
    obtain ⟨u,rfl⟩ := l
    obtain ⟨v,rfl⟩ := t
    exact ⟨.split u v,rfl⟩
  | comp _ _ l t =>
    obtain ⟨u,rfl⟩ := l
    obtain ⟨v,rfl⟩ := t
    exact ⟨.comp u v,rfl⟩

end GMP.Execution
