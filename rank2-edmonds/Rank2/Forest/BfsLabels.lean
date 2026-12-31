import Rank2.Forest.BfsQueue

/-! Local correctness of the stored labels. Newly seen vertices have
a path of the stored length. Relaxing a tie changes only the last
predecessor, and can only decrease its index. -/
set_option autoImplicit false
namespace Rank2.Forest.Bfs
open Graph
variable {m d : ℕ}

namespace Scan
variable {s t : Scan m} {u v a : Fin m} {E : Fin m → Fin m → Prop}

structure Good (s : Scan m) (u v : Fin m) : Prop where
  left : (s.label u).seen = true
  right : (s.label v).seen = true
  root : (s.label u).root = (s.label v).root
  short : (s.label v).depth ≤ (s.label u).depth + 1
  least : (s.label v).depth = (s.label u).depth + 1 → (s.label v).parent ≤ u

structure Grows (s t : Scan m) : Prop where
  seen : ∀ v, (s.label v).seen = true → (t.label v).seen = true
  root : ∀ v, (s.label v).seen = true → (t.label v).root = (s.label v).root
  depth : ∀ v, (s.label v).seen = true → (t.label v).depth = (s.label v).depth
  parent : ∀ v, (s.label v).seen = true → (t.label v).parent ≤ (s.label v).parent

theorem Good.grow (h : s.Good u v) (g : s.Grows t) : t.Good u v := by
  refine ⟨g.seen _ h.left, g.seen _ h.right, ?_, ?_, ?_⟩
  · rw [g.root _ h.left, g.root _ h.right, h.root]
  · rw [g.depth _ h.left, g.depth _ h.right]
    exact h.short
  · rw [g.depth _ h.left, g.depth _ h.right]
    exact fun e => (g.parent _ h.right).trans (h.least e)

structure Record (E : Fin m → Fin m → Prop) (s : Scan m) (v : Fin m) : Prop where
  first : (s.label v).root ≤ v
  early : (s.label v).root.val < s.next
  path : Walk E (s.label v).root v (s.label v).depth
  via : (s.label v).depth = 0 ∧ (s.label v).parent = v ∨
    ((s.label (s.label v).parent).seen = true ∧
     (s.label (s.label v).parent).root = (s.label v).root ∧
     E (s.label v).parent v ∧
     (s.label v).depth = (s.label (s.label v).parent).depth + 1)

structure Legal (E : Fin m → Fin m → Prop) (s : Scan m) : Prop where
  limit : s.next ≤ m
  marked : ∀ v, v.val < s.next → (s.label v).seen = true
  valid : ∀ v, (s.label v).seen = true → Record E s v

theorem Grows.of_label (h : ∀ a, (s.label a).seen = true → t.label a = s.label a) :
    s.Grows t :=
  ⟨fun a ha => by rw [h a ha, ha], fun a ha => by rw [h a ha],
   fun a ha => by rw [h a ha], fun a ha => by rw [h a ha]⟩

theorem Record.copy (h : Record E s v) (g : s.Grows t) (hs : s.next ≤ t.next)
    (he : t.label v = s.label v) : Record E t v := by
  constructor <;> rw [he]
  · exact h.first
  · exact h.early.trans_le hs
  · exact h.path
  · rcases h.via with h₀|⟨hp,hr,hp',he'⟩
    · exact .inl h₀
    · refine .inr ⟨g.seen _ hp,?_,hp',?_⟩
      · exact (g.root _ hp).trans hr
      · rw [g.depth _ hp]
        exact he'

theorem change_grows (s : Scan m) (hu : u ≤ (s.label v).parent) :
    s.Grows (s.change v u) :=
  ⟨fun a ha => (change_seen ..).trans ha,
   fun a _ => change_root .., fun a _ => change_depth ..,
   fun a _ => by by_cases he : a = v <;> simp [change,he,hu]⟩

theorem Legal.change (h : Legal E s) (hp : (s.label u).seen = true ∧ (s.label u).root = (s.label v).root)
    (he : E u v) (hd : (s.label v).depth = (s.label u).depth+1)
    (hu : u ≤ (s.label v).parent) : Legal E (s.change v u) := by
  refine ⟨h.limit,fun a ha => (change_seen ..).trans (h.marked a ha),?_⟩
  intro a ha
  rw [change_seen] at ha
  by_cases hn : a = v
  · subst a
    have hv := h.valid v ha
    refine ⟨?_,?_,?_,.inr ?_⟩
    · rw [change_root]
      exact hv.first
    · rw [change_root]
      exact hv.early
    · rw [change_root,change_depth]
      exact hv.path
    · have hp' : ((s.change v u).label v).parent = u := by simp [Scan.change]
      rw [hp',change_seen,change_root,change_root,change_depth,change_depth]
      exact ⟨hp.1,hp.2,he,hd⟩
  · exact (h.valid _ ha).copy (change_grows _ hu) le_rfl (Function.update_of_ne hn _ _)

theorem Legal.retire (h : Legal E s) : Legal E s.retire := by
  refine ⟨h.limit,h.marked,fun v hv => ?_⟩
  exact (h.valid _ hv).copy (Grows.of_label fun _ _ => rfl) le_rfl rfl

theorem Legal.advance (h : Legal E s) (hl : s.next < m)
    (hv : v.val = s.next) (ha : (s.label v).seen = true) : Legal E s.advance := by
  refine ⟨hl,?_,fun a hm => (h.valid _ hm).copy
    (Grows.of_label fun _ _ => rfl) (Nat.le_succ _) rfl⟩
  intro a hlt
  rcases (Nat.lt_succ_iff.mp hlt).eq_or_lt with he|he
  · have e : a = v := Fin.ext (he.trans hv.symm)
    subst a
    exact ha
  · exact h.marked a he

theorem Legal.unseen (h : Legal E s) (hv : (s.label v).seen = false) :
    s.next ≤ v.val := by
  by_contra! hn
  have he := h.marked v hn
  rw [hv] at he
  contradiction

variable [NeZero m]

theorem grows_add (hv : (s.label v).seen = false) (r u : Fin m) (k : ℕ) :
    s.Grows (s.add v r u k) :=
  .of_label fun a ha => label_add_ne (fun he => by
    subst a
    rw [hv] at ha
    contradiction) _ _ _ _

theorem Legal.seed (h : Legal E s) (hv : (s.label v).seen = false)
    (he : v.val = s.next) : Legal E (s.seed v) := by
  have hg : s.Grows (s.seed v) := .of_label fun a ha =>
    label_add_ne (fun eh => by subst a; rw [hv] at ha; contradiction) _ _ _ _
  have eq : (s.seed v).label v = ⟨true,v,v,0⟩ := label_add ..
  refine ⟨by change s.next < m; rw [← he]; exact v.isLt,?_,?_⟩
  · intro a ha
    rcases (Nat.lt_succ_iff.mp ha).eq_or_lt with ha'|ha'
    · have ea : a = v := Fin.ext (ha'.trans he.symm)
      rw [ea,eq]
    · exact hg.seen _ (h.marked a ha')
  · intro a ha
    by_cases e : a = v
    · subst a
      constructor <;> rw [eq]
      · change v.val < s.next+1
        rw [he]
        exact Nat.lt_succ_self _
      · exact .origin
      · exact .inl ⟨rfl,rfl⟩
    · have ea : (s.seed v).label a = s.label a := label_add_ne e _ _ _ _
      rw [ea] at ha
      exact (h.valid _ ha).copy hg (Nat.le_succ _) ea

theorem Legal.discover (h : Legal E s) (hv : (s.label v).seen = false)
    (ht : (s.label s.top).seen = true) (he : E s.top v) :
    Legal E (s.discover v) := by
  have hn : s.top ≠ v := by rintro hz; rw [hz,hv] at ht; contradiction
  have hg : s.Grows (s.discover v) := grows_add hv _ _ _
  have hz := h.valid _ ht
  refine ⟨h.limit, fun a ha => hg.seen _ (h.marked a ha),?_⟩
  intro a ha
  by_cases e : a = v
  · subst a
    constructor <;> rw [Scan.discover,label_add]
    · exact Fin.le_def.mpr (hz.early.le.trans (h.unseen hv))
    · exact hz.early
    · exact hz.path.step he
    · rw [label_add_ne hn]
      exact .inr ⟨ht,rfl,he,rfl⟩
  · have ea : (s.discover v).label a = s.label a := label_add_ne e _ _ _ _
    rw [ea] at ha
    exact (h.valid _ ha).copy hg le_rfl ea

end Scan

end Rank2.Forest.Bfs
