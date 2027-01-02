import NR15.Root.CompressClass
import NR15.Run.Speed

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Index
open NR53 NR15.DP NR15.Run Finset Flag.Symbol

abbrev Clan := Mem ℕ × Forest.Data × Mem ℕ
def seed (s : Mem ℕ) (i : ℕ) := if s i = 0 then i else s i - 1
def root (h : ℕ) (d : Clan) (i : ℕ) := Forest.climb d.2.1 (seed d.1 i) h
def leader (h : ℕ) (d : Clan) (i : ℕ) := seed d.2.2 (root h d i)
def combine (h : ℕ) (d : Clan) (i j : ℕ) : Clan :=
  let p := root h d i
  let q := root h d j
  (d.1,Forest.merge d.2.1 p q,store (store d.2.2 p (j+1)) q (j+1))
def start (m : Mem ℕ) : Clan := (m,Forest.zero,fun _ => 0)
def initial : Clan := start (fun _ => 0)

structure Family (N : Finset ℕ) (h : ℕ) (u : ℕ → ℕ) (d : Clan) : Prop where
  size : N.card < 2^h
  inner : ∀ i ∈ N, seed d.1 i ∈ N
  tree : ∃ r, Forest.Good N d.2.1 r ∧
    (∀ i ∈ N, seed d.2.2 (r (seed d.1 i)) = u i) ∧
    (∀ i ∈ N, ∀ j ∈ N, u i = u j → r (seed d.1 i) = r (seed d.1 j))

variable {F : Type} [Field F] [DecidableEq F] {M N X Y D S T V : Finset ℕ}
  {i j k l n p q h : ℕ} {u v w : ℕ → ℕ} {a b d : Clan}

theorem start_ok (g : DP.Heads N u) (c : N.card < 2^h)
    (s : Mem ℕ) (e : ∀ i ∈ N, seed s i = u i) :
    Family N h u (start s) := by
  refine ⟨c,?_,id,Forest.initial _,?_,?_⟩
  · intro i m
    change seed s i ∈ N
    rw [e _ m]; exact g.mem _ m
  · intro i m
    exact e _ m
  intro i m j l t
  exact (e _ m).trans (t.trans (e _ l).symm)

theorem empty_ok (c : N.card < 2^h) : Family N h id initial :=
  start_ok (DP.Heads.id _) c _ (fun _ _ => rfl)

theorem Family.get (g : Family N h u d) (m : i ∈ N) : leader h d i = u i := by
  obtain ⟨_,t,f,_⟩ := g.tree
  rw [leader,root,t.climb (g.inner _ m) g.size]
  exact f _ m

theorem Family.combine (g : Family N h u d) (m : Chief N u i) (v : Chief N u j) :
    Family N h (absorb u i j) (combine h d i j) := by
  obtain ⟨r,t,f,e⟩ := g.tree
  have q (l z : ℕ) (b : l ∈ N) (c : Chief N u z) :
      r (seed d.1 l) = r (seed d.1 z) ↔ u l = z := by
    constructor
    · intro y
      rw [← f _ b,y,f _ c.mem,c.fixed]
    exact fun y => e _ b _ c.mem (y.trans c.fixed.symm)
  have a := g.inner _ m.mem
  have b := g.inner _ v.mem
  simp only [Index.combine,root,t.climb a g.size,t.climb b g.size]
  refine ⟨g.size,g.inner,_,t.merge (t.root _ a) (t.root _ b) (t.fixed _ a) (t.fixed _ b),?_,?_⟩
  · intro l s
    have ni := (q l i s m)
    have nj := (q l j s v)
    by_cases y : u l = i ∨ u l = j
    · have w : Forest.after d.2.1 r (r (seed d.1 i)) (r (seed d.1 j)) (seed d.1 l)
          = r (seed d.1 j) ∨
          Forest.after d.2.1 r (r (seed d.1 i)) (r (seed d.1 j)) (seed d.1 l)
          = r (seed d.1 i) := by
        unfold Forest.after Forest.redirect
        split_ifs <;> grind
      have z : absorb u i j l = j := by unfold absorb; split <;> grind
      rw [z]
      rcases w with w|w <;> rw [w] <;> simp [seed,store]
    have n₁ := mt ni.mp (not_or.mp y).1
    have n₂ := mt nj.mp (not_or.mp y).2
    have eq : seed (store (store d.2.2 (r (seed d.1 i)) (j+1)) (r (seed d.1 j)) (j+1)) (r (seed d.1 l)) = u l := by
      rw [← f _ s]; unfold seed; simp only [store] at *
      unfold seed at n₁ n₂; simp only [n₁,n₂,ite_false]
    unfold Forest.after
    split_ifs <;> simp only [Forest.redirect,ite_eq_right n₁,ite_eq_right n₂,absorb,ite_eq_right (not_or.mp y).1] <;> exact eq
  intro l s k z a
  rw [Forest.after_iff,q l i s m,q k j z v,q l j s v,q k i z m]
  unfold absorb at a
  by_cases e' : u l = u k
  · exact .inl (e _ s _ z e')
  right; split_ifs at a <;> grind

theorem quick_combine : Quick F (fun z : ℕ × Clan × ℕ × ℕ => z.1)
    (fun z => combine z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  unfold combine root; quick

end NR15.Root.Index
