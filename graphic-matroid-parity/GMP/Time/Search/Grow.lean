import GMP.Time.Search.Buffer

/-!
# First touches in Grow

Each physical target copy reports only once. Along directed arcs a
mark is retained or an earlier mark is already present. For a small
graph use the same first-write rule directly on its target copies.
Together these suffice even when two copies of an input pair report
the same discovery.
-/

namespace GMP.Search.Grow

open Position UMP.HI Ordered

variable {V : Type} (D : Network V)

/-- First-write registers for a growing network. There is no need to
inspect global blocks, or to propagate a second mark on any arc. -/
structure Marks where
  mark : V → Option Position
  legal : ∀ ⦃u x⦄, mark u = some x → D.From x u
  source : ∀ ⦃x u⦄, D.source x u → ∃ z ≤ x, mark u = some z
  step : ∀ ⦃u v x⦄, D.arc u v → mark u = some x → ∃ z ≤ x, mark v = some z

theorem Marks.path {D : Network V} (M : Marks D) {x : Position} {u : V}
    (reach : D.From x u) : ∃ z ≤ x, M.mark u = some z := by
  induction reach with
  | start h => exact M.source h
  | step _ edge ih =>
    obtain ⟨y,le,mark⟩ := ih
    obtain ⟨z,le',mark'⟩ := M.step edge mark
    exact ⟨z,le'.trans le,mark'⟩

abbrev Touch := Position → ℕ → Prop

/-- A copy carries its original endpoint number. If the endpoint is
copied into a fresh graph its first-write register is local to that
graph. Each incident contact either writes it or finds an earlier
write. -/
structure Copies (V : Type) where
  targets : Finset V
  origin : V → ℕ
  mark : V → Option Position
  reaches : Position → V → Prop
  legal : ∀ ⦃v x⦄, v ∈ targets → mark v = some x → reaches x v
  visit : ∀ ⦃v x⦄, v ∈ targets → reaches x v → ∃ z ≤ x, mark v = some z

namespace Copies

def network (M : Marks D) (targets : Finset V) (origin : V → ℕ) : Copies V where
  targets := targets
  origin := origin
  mark := M.mark
  reaches := D.From
  legal := fun _ _ _ h => M.legal h
  visit := fun _ _ _ h => M.path h

variable (C : Copies V)

def assigned (x : Position) (j : ℕ) : Prop :=
  ∃ v ∈ C.targets, C.origin v = j ∧ C.reaches x v

def emitted (x : Position) (j : ℕ) : Prop :=
  ∃ v ∈ C.targets, C.origin v = j ∧ C.mark v = some x

theorem count (S : Finset (Position × ℕ)) (all : ∀ p ∈ S, C.emitted p.1 p.2) :
    S.card ≤ C.targets.card := by
  classical
  let name (v : V) := (C.mark v,C.origin v)
  let key (p : Position × ℕ) := (some p.1,p.2)
  have sub : S.image key ⊆ C.targets.image name := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨v,hv,orig,mark⟩ := all p hp
    exact Finset.mem_image.mpr ⟨v,hv,Prod.ext mark orig⟩
  have inj : Function.Injective key := fun _ _ eq =>
    Prod.ext (Option.some.inj (congrArg Prod.fst eq)) (congrArg (fun z : Option Position × ℕ => z.2) eq)
  have le := (Finset.card_le_card sub).trans Finset.card_image_le
  rwa [Finset.card_image_of_injective _ inj] at le

end Copies

inductive Feed : Touch → Touch → ℕ → Prop
  | empty : Feed (fun _ _ => False) (fun _ _ => False) 0
  | copies {V : Type} (C : Copies V) : Feed C.assigned C.emitted C.targets.card
  | union {a b : ℕ} {e f p q : Touch} : Feed e p a → Feed f q b →
      Feed (fun x j => e x j ∨ f x j) (fun x j => p x j ∨ q x j) (a+b)

namespace Feed

variable {e p : Touch} {a : ℕ} {x : Position} {j : ℕ}

theorem earlier (f : Feed e p a) (touch : e x j) : ∃ z ≤ x, p z j := by
  induction f with
  | empty => exact touch.elim
  | copies C =>
    obtain ⟨v,hv,orig,reach⟩ := touch
    obtain ⟨z,le,mark⟩ := C.visit hv reach
    exact ⟨z,le,v,hv,orig,mark⟩
  | union _ _ left right =>
    rcases touch with h | h
    · obtain ⟨z,le,out⟩ := left h
      exact ⟨z,le,.inl out⟩
    obtain ⟨z,le,out⟩ := right h
    exact ⟨z,le,.inr out⟩

theorem sound (f : Feed e p a) (out : p x j) : e x j := by
  induction f with
  | empty => exact out.elim
  | copies C =>
    obtain ⟨v,hv,orig,mark⟩ := out
    exact ⟨v,hv,orig,C.legal hv mark⟩
  | union _ _ left right => exact out.imp left right

theorem count (f : Feed e p a) (S : Finset (Position × ℕ))
    (all : ∀ z ∈ S, p z.1 z.2) : S.card ≤ a := by
  classical
  induction f generalizing S with
  | empty =>
    exact (Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr
      (fun z hz => all z hz))).le
  | copies C => exact C.count S all
  | @union a b e f p q _ _ left right =>
    let yes (z : Position × ℕ) := p z.1 z.2
    have l := left (S.filter yes) (fun _ h => (Finset.mem_filter.mp h).2)
    have r := right (S.filter (fun z => ¬yes z)) (fun z h =>
      (all z (Finset.mem_filter.mp h).1).resolve_left (Finset.mem_filter.mp h).2)
    have := Finset.card_filter_add_card_filter_not (s := S) yes
    omega

end Feed


variable {S : Type} (m : Model S V) (s : S) (k : ℕ) (xs : List GrowKey)

/-- An assignment from the physical representation of original
undiscovered endpoints. All targets were installed before scans began.
For two reported endpoints of a pair only the earlier input index
needs to be put in the discovery buffer. -/
structure Window where
  assigned : Touch
  emitted : Touch
  capacity : ℕ
  feed : Feed assigned emitted capacity
  frontier : Position
  advance : (∀ i, atSlot k i ≤ frontier) ∨
    ∃ i j, m.Free s k i j ∧ atSlot k i ≤ frontier
  cover : ∀ ⦃i j⦄, m.Free s k i j → atSlot k i ≤ frontier → assigned (atSlot k i) j
  physical : ∀ ⦃i j z⦄, m.Free s k i j → assigned z j →
    m.Free s (level z) (slot z) j
  kept : ∀ ⦃i j⦄, m.Free s k i j → emitted (atSlot k i) j →
    ∃ b ≤ j, m.Free s k i b ∧ growKey i b ∈ xs

namespace Window

variable {m s k xs} (W : Window m s k xs) {P : S → Prop} {i j : ℕ}

theorem reached (first : (grow m P k).First s (growKey i j)) :
    atSlot k i ≤ W.frontier := by
  rcases W.advance with full | ⟨a,b,live,le⟩
  · exact full i
  have order : i ≤ a := Prod.Lex.monotone_fst _ _ (first.2 (growKey a b) live)
  exact (Position.le_iff.mpr (.inr ⟨rfl,order⟩) : atSlot k i ≤ atSlot k a).trans le

include W in
theorem raised (r : m.Ready P k s) (first : (grow m P k).First s (growKey i j)) :
    W.emitted (atSlot k i) j := by
  obtain ⟨z,le,out⟩ :=
    W.feed.earlier (W.cover (i := i) (j := j) first.1 (W.reached first))
  have live : m.Free s (level z) (slot z) j := W.physical first.1 (W.feed.sound out)
  have cursor := (growing (i := i) (j := j) r first).free _ _ _ live
  have eq : atSlot k i = z := by
    apply le_antisymm _ le
    rw [Position.le_iff,level_slot,slot_slot]
    omega
  exact eq.symm ▸ out

include W in
theorem offered (r : m.Ready P k s) : Offered (grow m P k) s xs := by
  rintro ⟨i,j⟩ first
  obtain ⟨b,le,free,hb⟩ := W.kept first.1 (W.raised r first)
  have low : j ≤ b := (Prod.Lex.toLex_le_toLex'.mp
    (first.2 (growKey i b) free)).2 rfl
  have eq := le_antisymm le low
  subst b
  exact hb

end Window
end GMP.Search.Grow
