import GMP.Panels.FrozenPair
import GMP.Panels.FrozenSuffix

/-!
# The exchange component recovered from a maximal shell

XOR of the exit and tip paths removes the entire exterior prefix. Its
cardinality is the increase in level from the tip. The same argument
counts endpoints without assigning any scan multiplicity to a pair.
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open GMP.Search.Names Finset
open scoped symmDiff

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}

def pairs (i : ℕ) := Finset.univ.filter (fun p : Fin m => Sum.inl (p,false) ∈ h.members i)

def front (i : ℕ) := h.path (t.parent (h.bud i))

def active (i : ℕ) (x : Node n m) := h.path x ∆ h.path (h.family.row i).tip

theorem vertex_not_bud (hi : h.Outer i) (p : Fin m) (b : Bool) :
    (.inl (p,b) : Node n m) ≠ h.bud i := by
  obtain ⟨j,c,e⟩ := h.dummy (h.frame.date.records i hi.1.1).2.1
  have eq := (Prod.mk.inj e).2
  rw [bud,eq]
  simp

theorem mem_pair (hi : h.Outer i) (p : Fin m) (b : Bool) :
    p ∈ h.pairs i ↔ (.inl (p,b)) ∈ h.members i := by
  simp only [pairs,mem_filter,mem_univ,true_and]
  cases b
  · rfl
  · exact h.whole hi.1.1 p

theorem owner_pair (hi : h.Outer i) (p : Fin m) (b : Bool) :
    h.owner (.inl (p,b)) = num (h.bud i) ↔ p ∈ h.pairs i := by
  rw [owner,bud,h.shell_iff _ hi.1 hi.2,h.mem_pair hi p b]
  exact or_iff_left (h.vertex_not_bud hi p b)

theorem count (hi : h.Outer i) :
    (h.pairs i).card ≤ (Shell.Layout.labels a.positions m (num (h.bud i))).length := by
  apply le_trans _ (List.toFinset_card_le _)
  apply card_le_card_of_injOn Fin.val _ (Fin.val_injective.injOn)
  intro p hp
  rw [Finset.mem_coe,List.mem_toFinset,Shell.Layout.mem_labels]
  exact ⟨p.isLt,(h.owner_pair hi p false).mpr hp⟩

theorem front_size (hi : h.Outer i) : (h.front i).card = h.base i := by
  rw [front,h.path_size (h.parent_label hi),h.labelled (h.parent_label hi),(h.pending hi).2]

theorem front_sub (hi : h.Outer i) (mx : x ∈ h.members i) :
    h.front i ⊆ h.path x := by
  obtain ⟨q,eq,_⟩ := h.entrance hi mx
  have lab := h.frame.date.covered _ (h.frame.date.member hi.1.1) _ mx
  intro p hp
  rw [h.path_mem lab false,eq]
  exact List.mem_append_left _ ((h.path_mem (h.parent_label hi) false).mp hp)

theorem front_eq (hi : h.Outer i) : h.path (h.family.row i).tip = h.front i := by
  symm
  apply eq_of_subset_of_card_le (h.front_sub hi (h.frame.date.records i hi.1.1).2.2.1)
  rw [h.front_size hi,h.path_size (h.frame.date.labeled hi.1.1)]
  exact le_rfl

theorem active_eq (hi : h.Outer i) (mx : x ∈ h.members i) :
    h.active i x = h.path x \ h.front i := by
  rw [active,h.front_eq hi]
  ext p
  rw [mem_symmDiff,mem_sdiff]
  exact or_iff_left (fun bad => bad.2 (h.front_sub hi mx bad.1))

theorem active_sub (hi : h.Outer i) (mx : x ∈ h.members i) :
    h.active i x ⊆ h.pairs i := by
  obtain ⟨q,eq,_,inside⟩ := h.entrance hi mx
  have lab := h.frame.date.covered _ (h.frame.date.member hi.1.1) _ mx
  intro p hp
  rw [h.active_eq hi mx,mem_sdiff,h.path_mem lab false,front,
    h.path_mem (h.parent_label hi) false,eq] at hp
  have mem := (List.mem_append.mp hp.1).resolve_left hp.2
  exact (h.mem_pair hi p false).mpr (inside _ ((List.mem_cons.mp mem).resolve_left
    (h.vertex_not_bud hi p false)))

theorem active_size (hi : h.Outer i) (mx : x ∈ h.members i) :
    (h.active i x).card = h.level x - h.base i := by
  rw [h.active_eq hi mx,card_sdiff_of_subset (h.front_sub hi mx),h.front_size hi,
    h.path_size (h.frame.date.covered _ (h.frame.date.member hi.1.1) _ mx)]

theorem step_eq (hi : h.Outer i) (mx : x ∈ h.members i) :
    Shell.Layout.step a.positions (2*k+1) (num x) = (h.active i x).card := by
  have pos : Shell.Layout.owner a.positions (num x) = num (h.bud i) :=
    (h.shell_iff x hi.1 hi.2).mpr (Or.inl mx)
  rw [Shell.Layout.step,pos,h.height hi,h.active_size hi mx]
  rfl

theorem owner_scan (p : ℕ) (hp : p < a.positions.size)
    (scan : (Shell.Layout.atName a.positions p).scanned = true)
    (own : Shell.Layout.owner a.positions p ≠ 0) :
    ∃ i x, h.Outer i ∧ x ∈ h.members i ∧ p = num x ∧
      Shell.Layout.owner a.positions p = num (h.bud i) ∧ t.Listed x := by
  have nz : p ≠ 0 := by
    intro z
    exact own (by rw [z,Shell.Layout.owner,Shell.Layout.atName,h.positions.zero]; rfl)
  let x := Names.decode n m p
  have eq : num x = p := num_decode (Nat.pos_of_ne_zero nz) (h.positions.size ▸ hp)
  rw [← eq] at own scan ⊢
  have listed := (h.positions.scanned x).mp scan
  obtain ⟨i,keep,outer,mem,id⟩ := h.shell x own
  refine ⟨i,x,⟨keep,outer⟩,?_,rfl,id,listed⟩
  rcases mem with inside|e
  · exact inside
  have pend := (h.pending (i := i) ⟨keep,outer⟩).1.2
  have lab := GMP.Search.Change.listed_label h.ok listed
  rw [e] at lab
  exact Bool.noConfusion (pend.symm.trans lab)

include h in
theorem layout : Shell.Layout.Fits a.positions m (2*k+1) := by
  refine ⟨?_,h.names,?_⟩
  · rw [h.positions.size]
    unfold Tree.capacity
    omega
  intro p hp scan own
  obtain ⟨i,x,outer,mem,rfl,e,_⟩ := h.owner_scan p hp scan own
  rw [e,h.step_eq outer mem]
  exact (card_le_card (h.active_sub outer mem)).trans (h.count outer)

end GMP.Panels.FrozenChart
