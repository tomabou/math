import NR15.Root.Boundary

/-! Invariant of a partially contracted block. Only one marked
column needs to be compared when two blocks coalesce. All indices
outside the block or its pending demands see proportional entries. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS
open Matrix Finset
variable {F I H : Type} [Field F] [Fintype I] [DecidableEq I] [DecidableEq F]
  {K : Matrix I I F} {i j p q : I} {S C D M N : Finset I}
  {L : I → H} {t : Trial K L} {b w : Bool}

def Trial.Forces (t : Trial K L) (C D : Finset I) :=
  ∀ S, t.target S → ∀ i ∈ C, i ∈ S → D ⊆ S

theorem Trial.Forces.trans (v : t.Forces C D) (u : t.Forces D M) (n : D.Nonempty) :
    t.Forces C M := by
  obtain ⟨x,k⟩ := n
  exact fun S h i m l => u _ h _ k (v S h i m l k)

theorem Trial.Forces.join (v : t.Forces C D) (u : t.Forces C M) : t.Forces C (D ∪ M) :=
  fun _ h i m l => union_subset (v _ h i m l) (u _ h i m l)

theorem Trial.Forces.left (v : t.Forces C D) (u : t.Forces M D) : t.Forces (C ∪ M) D := by
  intro S h i m l
  rcases mem_union.mp m with y|y
  · exact v _ h _ y l
  exact u _ h _ y l

def col (K : Matrix I I F) (p : Option I) (x : I) : F :=
  p.elim 0 (K x)

structure Packet (t : Trial K L) (C : Finset I)
    (p : Option I) (M : Finset I) (ok : Bool) : Prop where
  present : C.Nonempty
  lead : ∀ i, p = some i → i ∈ C ∧ t.mark i
  tied : t.Forces C C
  need : t.Forces C M
  keep : ∀ S, t.target S → C ⊆ S → ok = true
  exterior : ok = true → ∀ i ∈ C, ∃ c, ∀ x ∉ C, x ∉ M → K x i = c * col K p x

namespace Packet
variable {r s : Option I}

theorem atom_marked (m : t.mark i) : Packet t {i} (some i) ∅ true where
  present := singleton_nonempty _
  lead j e := by obtain rfl := Option.some.inj e; exact ⟨mem_singleton_self _,m⟩
  tied _ _ j u v := singleton_subset_iff.mpr ((mem_singleton.mp u) ▸ v)
  need _ _ _ _ _ := empty_subset _
  keep _ _ _ := rfl
  exterior _ j u := ⟨1,fun _ _ _ => by simp [col,mem_singleton.mp u]⟩

theorem atom_shut (m : ¬t.mark i) : Packet t {i} none (hits K i) true where
  present := singleton_nonempty _
  lead _ e := by cases e
  tied _ _ j u v := singleton_subset_iff.mpr ((mem_singleton.mp u) ▸ v)
  need _ h j u v := Trial.shut h ((mem_singleton.mp u) ▸ v) m
  keep _ _ _ := rfl
  exterior _ j u := ⟨0,fun x _ g => by simpa [mem_singleton.mp u] using g⟩

theorem atom_banned (m : ¬t.allow i) : Packet t {i} none ∅ false where
  present := singleton_nonempty _
  lead _ e := by cases e
  tied _ _ j u v := singleton_subset_iff.mpr ((mem_singleton.mp u) ▸ v)
  need _ _ _ _ _ := empty_subset _
  keep _ h g := (m (t.permits h (g (mem_singleton_self _)))).elim
  exterior e := by cases e

theorem drop (h : Packet t C r M b) (a : N ⊆ M) (d : M ⊆ C ∪ N) :
    Packet t C r N b := by
  refine ⟨h.present,h.lead,h.tied,fun _ e i m k => a.trans (h.need _ e i m k),h.keep,?_⟩
  intro e i m
  obtain ⟨c,v⟩ := h.exterior e _ m
  exact ⟨c,fun x y z => v _ y fun k => (mem_union.mp (d k)).elim y z⟩

theorem final (h : Packet t C r M true) (a : M ⊆ C) (l : AllOrNone L C)
    (k : C ≠ univ) : Proper L K C := by
  have v := h.exterior rfl
  choose! c p using v
  refine ⟨h.present,k,l,c,col K r,fun i m j n => ?_⟩
  rw [p _ m _ (mem_compl.mp n) (fun e => mem_compl.mp n (a e)),mul_comm]

theorem wants (h : Packet t C r M b) (d : Packet t D s N w) (m : i ∈ M)
    (g : i ∈ D) : t.Forces C D :=
  fun _ e j n k => d.tied _ e _ g (h.need _ e j n k m)

theorem invalid (h : Packet t C r M b) (d : Packet t D s N false)
    (p : t.Forces C D) : Packet t C r M false := by
  refine {h with keep := ?_, exterior := fun e => by cases e}
  intro S e g
  obtain ⟨x,m⟩ := h.present
  have := d.keep S e (p _ e _ m (g m))
  contradiction

end Packet

end NR15.Root.DNS
