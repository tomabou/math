import GeneralMatching.Priority.Queue

/-!
未到達の根の予約のための階層。葉 v 自身の項と、代表ポインタで
v に直結する各葉の小計を、v の表に一件ずつ登録する。
-/
namespace GM.Priority
open Finset WM Search Owner
noncomputable section

abbrev Bid := Offer ℕ
abbrev Sheet := Trie.T (Queue ℕ)
abbrev Values := ℕ → Option Bid

def row (n : ℕ) (b : Sheet) (v : ℕ) := Trie.lookup n b v .empty
def low (n : ℕ) (b : Sheet) (v : ℕ) := Trie.summary (row n b v)
def entry (n : ℕ) (b : Sheet) (v u : ℕ) := Trie.get n (row n b v) u

def expected (n : ℕ) (S : Nodes) (p : ℕ → Mark) (f : Values) (b : Sheet) (v u : ℕ) :=
  if u = v then f v else if u ∈ S ∧ link p u = some v then low n b u else none

structure Sync (n : ℕ) (S : Nodes) (p : ℕ → Mark) (f : Values) (b : Sheet) : Prop where
  built : ∀ v ∈ S, Built n (row n b v)
  get : ∀ v ∈ S, ∀ u < 2^n, entry n b v u = expected n S p f b v u

variable {F H : Tree} {G : Network} {K : Cycles} {z a i j k v w e x u n m : ℕ}
  {r : ℕ → ℕ} {p : ℕ → Mark} {S T : Nodes} {q : Tags} {t : Atlas}
  {b : Sheet} {f : Values} {o : Option Bid} {d : Bid} {τ : ℝ}

@[simp] theorem empty_row (n v : ℕ) : row n .empty v = .empty := by
  simp [row,Trie.lookup]

theorem fresh (n : ℕ) (S : Nodes) (p : ℕ → Mark) :
    Sync n S p (fun _ => none) .empty := by
  constructor
  · intro v _; rw [empty_row]; exact empty _
  · intro v _ u _; simp [entry,expected,low]

namespace Sync
variable (s : Sync n F.leaves p f b) (h : Index F r p)
include s

theorem own (hv : v ∈ F.leaves) (len : v < 2^n) : entry n b v v = f v := by
  rw [s.get _ hv _ len,expected,if_pos rfl]

include h

theorem source_aux (hv : v ∈ F.leaves) (a : low n b v = some d) (m : ℕ)
    (bound : Owner.mass F p v < m) :
    ∃ u ∈ F.leaves, F.top u = F.top v ∧ f u = some d := by
  induction m generalizing v with
  | zero => omega
  | succ m ih =>
    obtain ⟨u,hu,e⟩ := (s.built _ hv).mem a
    change entry n b v u = _ at e
    rw [s.get _ hv _ hu,expected] at e
    split at e
    · exact ⟨v,hv,rfl,e⟩
    split at e
    · rename_i pt
      have step := h.next pt.1 pt.2
      have l := h.more pt.1 pt.2
      obtain ⟨w,hw,eq,val⟩ := ih pt.1 e (by omega)
      exact ⟨w,hw,eq.trans step.top.symm,val⟩
    contradiction

theorem source (hi : i ∈ F.R) (a : low n b (r i) = some d) :
    ∃ u ∈ F.leaves, F.top u = i ∧ f u = some d := by
  obtain ⟨u,hu,e,l⟩ := s.source_aux h (h.leaf (F.roots hi)) a _ (Nat.lt_succ_self _)
  exact ⟨u,hu,e.trans (Tree.top_eq hi (h.below (F.roots hi))),l⟩

theorem path (sm : Peel.Short n F.leaves) (hv : v ∈ F.leaves) (a : AtMost (low n b v) τ)
    (bound : F.I.card ≤ 2^m*Owner.mass F p v) :
    AtMost (low n b (r (F.top v))) τ := by
  induction m generalizing v with
  | zero =>
    cases e : link p v with
    | none => rwa [(h.last hv e).2]
    | some w => exact False.elim (Nat.not_lt_zero _ (h.follow hv bound e).1)
  | succ m ih =>
    cases e : link p v with
    | none => rwa [(h.last hv e).2]
    | some w =>
      have step := h.next hv e
      have l := s.get _ step.above _ (sm _ hv)
      rw [expected,if_neg (h.different hv e),if_pos ⟨hv,e⟩] at l
      rw [←step.top]
      exact ih step.above ((s.built _ step.above).pass (i:=v) (l.symm ▸ a : AtMost (entry n b w v) τ))
        (h.follow hv bound e).2

theorem dominates (sm : Peel.Short n F.I) (hv : v ∈ F.leaves) (a : AtMost (f v) τ) :
    AtMost (low n b (r (F.top v))) τ := by
  have l := sm.sub F.leaves_sub
  rw [←s.own hv (l _ hv)] at a
  exact s.path h l hv ((s.built _ hv).pass a) (h.limit hv sm.card)

end Sync
end
end GM.Priority

