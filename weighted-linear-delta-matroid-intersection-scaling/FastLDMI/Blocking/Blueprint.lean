import FastLDMI.Blocking.Band
import FastLDMI.Blocking.Connecting
import FastLDMI.Blocking.Width

/-!
A scalar description of a local instance. Each real exit stores one
actual voucher and the dummy exits encode missing sizes by zero.
-/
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

variable {U : Type} [DecidableEq U]
    {l : Ladder (V T I R) U} {p : Places U (V T I R)}
    {G : Records U K} {v : U → Word (V T I R) K} {claim : U → Finset I}
    {Q J : Finset U} {z : Option (V T I R → K)} {c : V T I R} {o : U}

    {m : U → U} {g : U → ℤ} {label : U → V T I R} {B : Stock T I R K}
    {h : ℤ} {k : ℕ} {i' j' y' : U}


structure Blueprint (M : Mat (Axes T I) K) (F : Frozen T I R K) (d : ℕ)
    (P : Finset (Finset (V T I R))) (H : Finset (V T I R)) (u : Family T I R K)
    (B : Stock T I R K) (l : Ladder (V T I R) U) (m : U → U) (g : U → ℤ)
    (h : ℤ) (label : U → V T I R) (v : U → Word (V T I R) K)
    (claim : U → Finset I) : Prop extends l.Pins m where
  focus : Focus M F d P H
  truth : Truth M F d P u
  stock : Ready F d P u B
  bottom : Bottom F d H h
  align : l.blocks = blocks F P H
  depth : ∀ ⦃c⦄, c ∈ l.blocks → l.depth c = peak (packets d B c)
  origin : Relabel l.sources (dais H univ) label
  inherited : ∀ ⦃c⦄, c ∈ l.blocks → ∀ ⦃i⦄, i ∈ l.sources →
    (l.inherited c = some i ↔ label i = c)
  source : ∀ ⦃i⦄, i ∈ l.sources → g i = h ∧ v i = Word.single (label i) 1
  mute : ∀ ⦃i⦄, i ∉ l.ordinary → v i = none
  balance : ∀ ⦃i⦄, i ∈ l.q.base → g i + g (m i) = 2*F.atCut d H + 1
  entrance : ∀ ⦃c k⦄, l.Stage c k →
    g (l.atStep c k) = 2*F.atCut d H - base F d c - 2*k ∧
    (l.Needs c k → v (l.atStep c k) = none) ∧
    (¬l.Needs c k → label (l.atStep c k) = leftOf c ∧
      v (l.atStep c k) = Word.single (leftOf c) 1)
  exit : ∀ ⦃c k⦄, l.Stage c k → ∀ ⦃y⦄, l.Pick c k y →
    g y = base F d c + 2*((k:ℤ)+1) ∧ label y = c ∧ (v y = none ∨
      ∃ e ∈ packets d B c, e.1 = k+1 ∧ v y = e.2.1 ∧ claim y = e.2.2.toFinset)
  full : ∀ ⦃c⦄, c ∈ l.blocks → ∀ e ∈ packets d B c,
    ∃ y, l.Pick c (e.1-1) y ∧ v y = e.2.1
  gaps : l.NoGaps

namespace Blueprint
variable (r : Blueprint M F d P H u B l m g h label v claim)
include r


theorem here (a : c ∈ l.blocks) : c ∈ blocks F P H := r.align ▸ a

theorem available (a : c ∈ l.blocks) : Offers d P u c (packets d B c) :=
  r.stock.atBlock r.truth.toRows (r.here a)

theorem right (a : c ∈ l.blocks) : Right c := (blocks_mem.mp (r.here a)).2.1

theorem awake (a : c ∈ l.blocks) : Awake P c := (blocks_mem.mp (r.here a)).2.2.2

theorem standalone (a : c ∈ l.blocks) : l.inherited c = none ↔ leftOf c ∈ H := by
  constructor
  · intro e
    by_contra f
    obtain ⟨i,b,n⟩ := r.origin.onto _ ((r.focus.alone (r.here a)).mpr f)
    rw [(r.inherited a b).mpr n] at e
    contradiction
  intro f
  cases e : l.inherited c with
  | none => rfl
  | some i =>
    have b := r.tip a e
    have k := r.origin.mem b
    rw [(r.inherited a b).mp e] at k
    exact False.elim ((r.focus.alone (r.here a)).mp k f)

theorem names : l.Names ⟨label,leftOf⟩ where
  source := r.origin.inj
  sourceMate := fun i m c a e => r.focus.not_mate (r.here a)
    ((show label i = leftOf c from e) ▸ r.origin.mem m)
  sourceName := fun _ m _ a => (r.inherited a m).symm
  apart := fun _ _ c b => (r.right c).apart (r.right b)
  inject := fun _ _ c b => (r.right c).inj (r.right b)
  enter := fun _ s e => ((r.entrance s).2.2 (by simp [Ladder.Needs,e])).1
  leave := fun _ _ s _ b => (r.exit s b).2.1

theorem units : l.Values v ⟨label,leftOf⟩ where
  source := by
    intro i a
    funext j
    simp [values,(r.source a).2]
  enter := by
    intro c s e
    funext j
    simp [values,((r.entrance s).2.2 (by simp [Ladder.Needs,e])).2]

theorem exits (a : y' ∈ l.q.Y) : ∃ c k, l.Stage c k ∧ l.Pick c k y' := by
  obtain ⟨c,k,s,w⟩ := r.allX _ (r.inX a)
  exact ⟨_,_,s,a,w.symm⟩

theorem lock (a : l.arrow m i' j') : g i' + g j' = 2*F.atCut d H := by
  rcases a with ⟨y,q,rfl,rfl⟩|⟨c,k,s,w,rfl⟩
  · obtain ⟨c,k,s,t⟩ := r.exits q
    have := (r.exit s t).1
    have := (r.entrance s).1
    have := r.balance (Selector.right q)
    have := r.balance (Selector.left (r.whereX s))
    rw [t.2]; omega
  rw [(r.entrance s).1]
  cases k with
  | zero =>
    have m := r.tip s.1 w
    have n := r.origin.mem m
    rw [(r.inherited s.1 m).mp w] at n
    have := r.focus.bottom_level r.bottom n
    obtain ⟨a,rfl⟩ := r.focus.unpaired (r.here s.1) ((r.focus.alone (r.here s.1)).mp n)
    rw [base_tip,(r.source m).1]; omega
  | succ k =>
    rw [(r.exit (s.early (Nat.le_succ _)) w).1]
    omega

end Blueprint

end
end FastLDMI.Blocking.Regions
