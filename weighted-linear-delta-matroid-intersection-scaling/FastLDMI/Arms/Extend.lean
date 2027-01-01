import FastLDMI.Arms.Ranking

/-! # Strictly higher choices extend, preserving all previous pairs

This is an existence argument used to refute lack of maximality. It
does not call for enumerating subsets during the search.
-/
open Finset
namespace FastLDMI.Arms.Ranking

variable {G L : Type} {J : G → Type} {a : Ranking G L J} {j k : ∀ i, J i}
    {d e : Finset L} {x y : L}

structure Partial (a : Ranking G L J) (j : ∀ i, J i) (d : Finset L) : Prop where
  can : ∀ x ∈ d, a.can j x
  single : ∀ x ∈ d, ∀ y ∈ d, a.group x = a.group y → a.level x = a.level y → x = y

def Full (a : Ranking G L J) (j : ∀ i, J i) (d : Finset L) :=
  ∀ x, a.can j x → ∃ y ∈ d, a.group y = a.group x ∧ a.level y = a.level x

namespace Partial
variable (p : a.Partial j d)
include p

theorem fill [Fintype L] : ∃ e, d ⊆ e ∧ a.Partial j e ∧ a.Full j e := by
  classical
  let U := univ.powerset.filter (fun f => d ⊆ f ∧ a.Partial j f)
  have h : d ∈ U := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),Subset.rfl,p⟩
  obtain ⟨e,m,w⟩ := exists_max_image U Finset.card ⟨d,h⟩
  obtain ⟨sub,q⟩ := (mem_filter.mp m).2
  refine ⟨e,sub,q,?_⟩
  intro x use
  by_contra no
  have fresh : x ∉ e := fun b => no ⟨x,b,rfl,rfl⟩
  have inc : a.Partial j (insert x e) := by
    constructor
    · intro i n
      rcases mem_insert.mp n with rfl|t
      · exact use
      exact q.can i t
    intro i n v o g l
    rcases mem_insert.mp n with rfl|u <;> rcases mem_insert.mp o with rfl|t
    · rfl
    · exact (no ⟨v,t,g.symm,l.symm⟩).elim
    · exact (no ⟨i,u,g,l⟩).elim
    exact q.single i u v t g l
  have bad := w (insert x e) (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
    sub.trans (subset_insert ..),inc⟩)
  rw [card_insert_of_notMem fresh] at bad
  exact Nat.not_succ_le_self _ bad

variable (q : a.Full j d)
include q

theorem complete : a.toTrack.Prefix d := by
  refine ⟨p.single,?_⟩
  intro x m t
  obtain ⟨y,g,l⟩ := a.filled x (a.level x - 1) (by omega)
  have f : a.toTrack.follows x y := ⟨g.symm,by omega⟩
  obtain ⟨z,e,h,b⟩ := q y ((p.can x m).lower f)
  exact ⟨z,e,f.1.trans h.symm,by rw [b]; exact f.2⟩

theorem contains (k : a.ends j x) : x ∈ d := by
  obtain ⟨y,m,g,l⟩ := q x (.inl k)
  rcases p.can y m with e|e
  · exact (e.unique k g) ▸ m
  rw [g,l,k.height_eq] at e
  exact (lt_irrefl _ e).elim

theorem encoded [DecidableEq G] : a.Encoded d j := by
  intro x
  constructor
  · intro m
    obtain ⟨n,v⟩ := Track.mem_top.mp m
    rcases p.can x n with h|h
    · exact h
    cases e : a.key (a.group x) (j (a.group x)) with
    | none => rw [height,e] at h; exact (Nat.not_lt_zero _ h).elim
    | some y =>
      have g := a.local_key _ _ _ e
      rw [reaches e] at h
      exact ((Nat.lt_of_succ_lt_succ h).not_ge (v y (p.contains q (chosen e)) g)).elim
  intro k
  refine Track.mem_top.mpr ⟨p.contains q k,fun y m g => ?_⟩
  have b := (p.can y m).le
  rw [g,k.height_eq] at b
  exact Nat.le_of_succ_le_succ b

end Partial

variable [Fintype L] [DecidableEq G]

theorem grow (p : a.toTrack.Prefix d) (r : a.Encoded d j) (h : a.Up j k) :
    ∃ e, d ⊆ e ∧ a.toTrack.Prefix e ∧ a.Encoded e k := by
  have b : a.Partial k d := ⟨fun _ m => (r.can m).rise h,p.unique⟩
  obtain ⟨f,s,c,m⟩ := b.fill
  exact ⟨f,s,c.complete m,c.encoded m⟩

theorem generate (a : Ranking G L J) (j : ∀ i, J i) :
    ∃ d, a.toTrack.Prefix d ∧ a.Encoded d j := by
  have b : a.Partial j ∅ := ⟨by simp,by simp⟩
  obtain ⟨d,_,p,c⟩ := b.fill
  exact ⟨d,p.complete c,p.encoded c⟩

end FastLDMI.Arms.Ranking
