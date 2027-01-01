import FastLDMI.Blocking.Gamut
import FastLDMI.Blocking.DeckEdge

/-! Decode a local address. These fields contain the scalar metadata,
including the grade of each hidden position and its visible mate. -/
namespace FastLDMI.Blocking.Regions
open LDMI HI Finset Frozen
noncomputable section

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
  {F : Frozen T I R K} {d : ℕ} {t : Finset T} {s : Finset I}
  {P : Finset (Finset (V T I R))} {C D H : Finset (V T I R)}
  {x y i j : V T I R} {a : R} {b : I}

variable [Field K] [Fintype T] [Fintype I] [Fintype R] {M : Mat (Axes T I) K}
variable {u : Family T I R K}


open Layers

abbrev Body (T I R K : Type) := Word (V T I R) K × List I
abbrev Card (T I R K : Type) := Slot (V T I R) (Body T I R K)
abbrev Layout (T I R K U : Type) := Deck (V T I R) (Body T I R K) U

variable {U : Type} [DecidableEq U] [Fintype U] {B : Stock T I R K}
  {q : Layout T I R K U} {i' j' : U} {k : ℕ} {c : V T I R} {h : ℤ}

def width (d : ℕ) (B : Stock T I R K) (x : V T I R) := peak (packets d B x)

abbrev Indexed (F : Frozen T I R K) (d : ℕ) (P : Finset (Finset (V T I R)))
    (H : Finset (V T I R)) (B : Stock T I R K) (q : Layout T I R K U) :=
  q.Good (dais H univ) (blocks F P H) (width d B) (packets d B)

abbrev rungs (F : Frozen T I R K) (d : ℕ) (P : Finset (Finset (V T I R)))
    (H : Finset (V T I R)) (B : Stock T I R K) (q : Layout T I R K U) :=
  q.ladder (blocks F P H) (width d B)


namespace Layout

def value (D h : ℤ) (f : V T I R → ℤ) (p : Card T I R K) : ℤ :=
  match p.2 with
  | .source => h
  | .step k => D - f p.1 - 2*k
  | .out k _ => f p.1 + 2*((k:ℤ)+1)

def grade (q : Layout T I R K U) (D h : ℤ) (f : V T I R → ℤ) (i : U) : ℤ :=
  match q.read i with
  | none => 0
  | some (p,b) => if b then D+1-value D h f p else value D h f p

def key (q : Layout T I R K U) (deflt : V T I R) (i : U) : V T I R :=
  match q.read i with
  | none => deflt
  | some ((c,.step _),_) => leftOf c
  | some ((c,_),_) => c

def copy (q : Layout T I R K U) (i : U) : Word (V T I R) K :=
  match q.read i with
  | some ((c,.source),false) => Word.single c 1
  | some ((c,.step k),false) =>
    if k = 0 ∧ q.origin c = none then Word.single (leftOf c) 1 else none
  | some ((_,.out _ (some t)),false) => t.1
  | _ => none

def items (q : Layout T I R K U) (i : U) : List I :=
  match q.read i with
  | some ((_,.out _ (some t)),false) => t.2
  | _ => []

def claim (q : Layout T I R K U) (i : U) := (items q i).toFinset

def member (q : Layout T I R K U) (i : U) : Bool :=
  match q.read i with
  | some ((_,.step _),_) | some ((_,.out _ _),_) => true
  | _ => false

def terminal (q : Layout T I R K U) (i : U) : Bool :=
  match q.read i with
  | some ((_,.source),false) => true
  | _ => false

omit [Field K] [DecidableEq T] [DecidableEq I] [DecidableEq R] [Fintype T] [Fintype I]
    [Fintype R] [DecidableEq U] in
theorem terminal_iff {W : Finset (V T I R)} {f : V T I R → ℕ} :
    terminal q i' ↔ i' ∈ (q.ladder W f).sources := by
  rw [Deck.src_iff]
  unfold terminal Deck.defined
  rcases t : q.read i' with _|⟨⟨c,_|k|⟨k,e⟩⟩,b⟩
  · simp
  all_goals cases b <;> simp

omit [DecidableEq T] [DecidableEq I] [DecidableEq R] [Fintype T] [Fintype I]
    [Fintype R] in
theorem mute {W : Finset (V T I R)} {f : V T I R → ℕ}
    (m : i' ∉ (q.ladder W f).ordinary) : copy q i' = none := by
  unfold copy
  rcases t : q.read i' with _|⟨⟨c,_|k|⟨k,e⟩⟩,b⟩
  · rfl
  · cases b
    · exact False.elim (m (mem_union_left _ (Deck.src_iff.mpr ⟨_,t⟩)))
    rfl
  · cases b
    · exact False.elim (m (mem_union_right _ (Selector.left (Deck.x_iff.mpr ⟨_,_,t⟩))))
    rfl
  cases b
  · exact False.elim (m (mem_union_right _ (Selector.right (Deck.y_iff.mpr ⟨_,_,_,t⟩))))
  cases e <;> rfl

end Layout


namespace Indexed
variable (r : Indexed F d P H B q)
include r


omit [Fintype R] in
theorem balanced (D h : ℤ) (f : V T I R → ℤ) (a : i' ∈ q.selector.base) :
    Layout.grade q D h f i' + Layout.grade q D h f (q.mate i') = D+1 := by
  obtain ⟨_,e⟩ := Deck.visible a
  simp [Layout.grade,e,Deck.Good.flip r e]

omit [Fintype R] in
theorem member :
    Layout.member q i' = true ↔ i' ∈ q.selector.quad q.mate := by
  have split (j : U) (t : Layout.member q j = true) :
      j ∈ q.selector.base ∨ q.mate j ∈ q.selector.base := by
    unfold Layout.member at t
    rcases a : q.read j with _|⟨⟨c,_|k|⟨k,e⟩⟩,b⟩
    · simp [a] at t
    · simp [a] at t
    · cases b
      · exact .inl (Selector.left (Deck.x_iff.mpr ⟨_,_,a⟩))
      exact .inr (Selector.left (Deck.x_iff.mpr ⟨_,_,Deck.Good.flip r a⟩))
    cases b
    · exact .inl (Selector.right (Deck.y_iff.mpr ⟨_,_,_,a⟩))
    exact .inr (Selector.right (Deck.y_iff.mpr ⟨_,_,_,Deck.Good.flip r a⟩))
  have both (j : U) (z : j ∈ q.selector.base) :
      Layout.member q j = true ∧ Layout.member q (q.mate j) = true := by
    rcases mem_union.mp z with w|w
    · obtain ⟨_,_,a⟩ := Deck.x_iff.mp w
      unfold Deck.defined at a
      simp [Layout.member,a,Deck.Good.flip r a]
    obtain ⟨_,_,_,a⟩ := Deck.y_iff.mp w
    unfold Deck.defined at a
    simp [Layout.member,a,Deck.Good.flip r a]
  constructor
  · intro h
    rcases split _ h with a|a
    · exact mem_union_left _ a
    exact mem_union_right _ (mem_image.mpr ⟨_,a,Deck.Good.invol r _⟩)
  intro h
  rcases mem_union.mp h with a|a
  · exact (both _ a).1
  obtain ⟨_,m,rfl⟩ := mem_image.mp a
  exact (both _ m).2

end Indexed
end
end FastLDMI.Blocking.Regions
