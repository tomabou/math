import GMP.Time.Search.Transfer

/-!
# Exposed tokens at initialization and ordinary Grow

For a fresh ordinary pair the seed has a new leaf port. No parent
link is needed until this pair is absorbed by a cut.
-/

namespace GMP.Search.Cuts.Family

open GMP.Graphic UMP.HI Names Ordered.Input

variable {V : Type} {f : Family V} {t w : State V Bit} {x z b : V} {p : Token V}

def empty (v : V) : Family V :=
  ⟨0,fun _ => ⟨∅,v,v,0⟩,fun _ => none,fun _ => none⟩

variable [Fintype V] [DecidableEq V]

theorem empty_sound (v : V) (c : Config V) (M : V → V → Bit) :
    (empty v).Sound (c.start M) := by
  constructor
  · constructor
    · exact fun _ _ => rfl
    · exact fun _ _ _ _ e => e
    · intro _ _ _ eq; contradiction
    · intro p on _
      cases p with
      | raw z => exact ⟨z,rfl,.inl rfl⟩
      | wall i => exact (Nat.not_lt_zero _ on).elim
  · simp [Config.start,empty]
  · exact fun _ h => (Nat.not_lt_zero _ h).elim
  · intro _ _ _ e; contradiction
  · exact fun _ h => (Nat.not_lt_zero _ h).elim
  · intro _ _ _ e; contradiction
  · exact fun _ _ _ h => (Nat.not_lt_zero _ h).elim
  exact fun _ h => (Nat.not_lt_zero _ h).elim

omit [Fintype V] in
def paired (f : Family V) (b z : V) := {f with port := Function.update f.port b (some (.raw z))}

theorem Sound.port_neq (h : f.Sound t) (self : t.block b = b) (old : t.block x = x)
    (p : f.port b = some (.raw x)) : False := by
  have H : ({x} : Finset V) = region t b := (h.endpoint _ self _ p).2.2
  have mem : x ∈ region t b := H ▸ Finset.mem_singleton_self _
  obtain ⟨eq,ne⟩ := mem_region.mp mem
  exact ne (old.symm.trans eq)

theorem pair_region (u : Transfer t w b [z]) (single : ∀ x ∈ [b,z], Single t x) :
    region w b = {z} := by
  ext x
  rw [mem_region,u.into,Finset.mem_singleton,List.mem_cons,List.mem_singleton]
  constructor
  · rintro ⟨eq|eq,ne⟩
    · exact (ne (single b List.mem_cons_self x eq)).elim
    exact single z (by simp) x eq
  rintro rfl
  exact ⟨.inr (u.names _ (by simp)),fun e => u.diff (by simp [e])⟩

theorem paired_ports (h : f.Sound t) (u : Transfer t w b [z])
    (single : ∀ x ∈ [b,z], Single t x) : (paired f b z).Ports w := by
  have old (x) (self : w.block x = x) : t.block x = x := by
    by_cases e : x = b
    · subst x; exact u.seed
    exact (u.away self e).1
  constructor
  · exact fun x self => h.seed _ (old x self)
  · intro x self e
    by_cases eq : x = b
    · subst x; simp [paired] at e
    obtain ⟨prior,no⟩ := u.away self eq
    have absent : f.port x = none := by simpa [paired,eq] using e
    intro y hit
    by_cases ne : y = x
    · exact ne
    have mem : y ∈ region w x := mem_region.mpr ⟨hit,ne⟩
    rw [u.preserve prior no] at mem
    exact h.idle x prior absent y (mem_region.mp mem).1
  · intro x self p e
    by_cases eq : x = b
    · subst x
      have same : Token.raw z = p := by simpa [paired] using e
      subst p
      exact ⟨True.intro,h.seed _ (u.names z (by simp)),(pair_region u single).symm⟩
    obtain ⟨prior,no⟩ := u.away self eq
    have oldp : f.port x = some p := by simpa [paired,eq] using e
    rw [u.preserve prior no]
    exact h.endpoint x prior p oldp
  · intro p on loose
    obtain ⟨x,prior,e⟩ := h.all p on loose
    by_cases member : x ∈ [b,z]
    · have none := h.port_none prior (single x member)
      have hp := e.resolve_right (by simp [none])
      subst p
      rcases List.mem_cons.mp member with rfl|mem
      · exact ⟨_,u.at_seed,.inl rfl⟩
      exact ⟨_,u.at_seed,.inr (by simp [paired,List.mem_singleton.mp mem])⟩
    have ne : x ≠ b := fun v => member (by simp [v])
    exact ⟨x,u.survives prior member,e.imp_right (by simp [paired,ne])⟩

theorem paired_sound (h : f.Sound t) (u : Transfer t w b [z])
    (single : ∀ x ∈ [b,z], Single t x)
    (cuts : w.cuts = t.cuts) (times : w.tick = t.tick) (pairs : w.dummy = t.dummy) :
    (paired f b z).Sound w := by
  refine ⟨paired_ports h u single,?_,?_,?_,?_,h.below,h.least,h.order⟩
  · rw [cuts]; exact h.range
  · rw [times,pairs]; exact h.records
  · intro x self i e
    by_cases eq : x = b
    · subst x; simp [paired] at e
    exact h.external _ (u.away self eq).1 _ (by simpa [paired,eq] using e)
  · intro i hi
    obtain ⟨x,prior,sub⟩ := h.localAt i hi
    obtain ⟨y,self,inc⟩ := u.shifted prior
    exact ⟨y,self,sub.trans inc⟩

end GMP.Search.Cuts.Family
