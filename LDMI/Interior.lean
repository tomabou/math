import LDMI.Append

/-! Old selected pieces can be transferred to the interior of a new
flower, in either direction for admissibility. Only the new tip needs
separate treatment. -/
open Finset
namespace LDMI.Gather
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {z : Site V} {x y i j k h a b u v : V} {t : Wood V} {m : V → V}
  {J P Q S L : Finset V}
set_option linter.unusedSectionVars false

variable (w : Gather I r z t J a b)
include w
local notation "U" => r.d.group J
local notation "H" => t.combine r z I.f J a b
local notation "p" => t.par a
local notation "tip" => I.f.mate b

theorem old (hi : i ∈ U) : i ∈ r.live I.f := w.ins.part_live hi
theorem no_tip : tip ∉ U := fun hi => w.ins.free.2 (w.old hi)
theorem below : ((H).d.below b) = r.d.cuts ∩ U := w.ins.below
theorem child (hk : k ∈ J) : k ∈ ((H).d.below b) :=
  w.below.symm ▸ mem_inter.mpr ⟨w.tree.cut (w.sub hk),w.bag hk (r.d.center _)⟩

theorem hit (hk : k ∈ z.labels r) (hi : i ∈ U) (he : i ∈ r.d.inside k) : k ∈ ((H).d.below b) := by
  rw [w.below]
  have h := w.own hi
  have m := w.home hi
  rw [Wood.area_seen (w.sub h)] at m
  refine mem_inter.mpr ⟨z.label_sub _ hk,?_⟩
  rcases w.tree.trich (w.top h) hk with e|e|e
  · rw [e]; exact w.bag h (r.d.center _)
  · exact w.bag h (r.d.under _ (Dual.mem_below.mp e).2)
  exact False.elim (disjoint_left.mp e m (r.d.under _ he))

theorem desc : ((H).d.below b) ⊆ z.labels r := by
  intro k hk
  rw [w.below] at hk
  obtain ⟨c,m⟩ := mem_inter.mp hk
  obtain ⟨h,hh,e⟩ := mem_biUnion.mp m
  rcases Dual.mem_bag.mp e with u|u
  · subst k; exact w.label hh
  exact w.tree.label_down (w.label hh) c u

theorem inside (hk : k ∈ ((H).d.below b)) : (H).d.inside k = r.d.inside k :=
  (w.ins.still (w.desc hk)).inside
theorem price (hk : k ∈ ((H).d.below b)) : (H).d.q k = r.d.q k :=
  w.ins.q (z.label_sub _ (w.desc hk))

theorem same (hi : i ∈ U) (hj : j ∈ U) :
    (H).d.Tight (H).A i j ↔ r.d.Tight r.A i j := by
  change (r.wrap _ _ _ _ _ _).d.Tight (r.wrap _ _ _ _ _ _).A i j ↔ _
  rw [Dual.tight_iff,Dual.tight_iff,Edge,w.ins.same (w.old hi) (w.old hj) (iff_of_true hi hj),
    w.ins.slack_old (w.old hi) (w.old hj)]
  rfl

theorem copy (hi : i ∈ U) : (H).d.Tight (H).A tip i ↔ r.d.Tight r.A p i := by
  have e := w.ins.tip_tight (w.old hi)
  rw [and_iff_right hi] at e
  exact ⟨fun g => e.mp ((H).d.flip w.ins.alt g),fun g => (H).d.flip w.ins.alt (e.mpr g)⟩

theorem apart (z0 : Apart r.d (z.labels r) P Q) : Apart (H).d ((H).d.below b) P Q := by
  refine ⟨z0.disj,?_⟩
  intro k hk
  rw [w.inside hk]; exact z0.cuts _ (w.desc hk)

theorem tip_apart (s : P ⊆ U) : Apart (H).d ((H).d.below b) {tip} P := by
  refine ⟨disjoint_singleton_left.mpr (fun h => w.no_tip (s h)),?_⟩
  intro k hk
  rw [w.inside hk]
  exact Or.inl (disjoint_singleton_left.mpr (fun m => w.ins.free.2
    (w.tree.toOrdinary.body (z.label_sub _ (w.desc hk)) m)))

theorem old_legal (s : P ⊆ U) (e : Legal (H).d (H).A ((H).d.below b) P m) :
    Legal r.d r.A (z.labels r) P m := by
  refine ⟨e.partialM.mono (fun _ hi _ hj => (w.same (s hi) (s hj)).mp),?_⟩
  intro k hk hp
  by_cases ne : (P ∩ r.d.inside k).Nonempty
  · obtain ⟨i,hi⟩ := ne
    have u := w.hit hk (s (mem_inter.mp hi).1) (mem_inter.mp hi).2
    rw [← w.inside u]
    exact e.cap k u (by rw [w.price u]; exact hp)
  rw [not_nonempty_iff_eq_empty.mp ne]
  simp [ports]

theorem new_sharp (e : Sharp r.d (z.labels r) P m) : Sharp (H).d ((H).d.below b) P m := by
  intro k hk
  rw [w.inside hk]; exact e _ (w.desc hk)

theorem firm (s : P ⊆ U) (e : Firm r.d r.A (z.labels r) P x L) :
    Firm (H).d (H).A ((H).d.below b) P x L := by
  obtain ⟨m,l⟩ := e
  refine ⟨m,⟨l.mem,l.hole,?_,w.new_sharp l.sharp⟩,?_⟩
  · exact l.pm.mono fun _ hi _ hj => (w.same (s (mem_erase.mp hi).2) (s (mem_erase.mp hj).2)).mpr
  exact fun n h => l.force n (w.old_legal s h)

theorem certain (s : P ⊆ U) (e : Certain r.d r.A (z.labels r) P) :
    Certain (H).d (H).A ((H).d.below b) P := by
  obtain ⟨m,h,u⟩ := e.solid
  refine ⟨⟨m,h.mono (fun _ hi _ hj => (w.same (s hi) (s hj)).mpr),w.new_sharp u⟩,?_⟩
  exact fun n hn q hq =>
    e.agree n ⟨w.old_legal s hn.toLegal,hn.holes⟩ q ⟨w.old_legal s hq.toLegal,hq.holes⟩

theorem carries (s : P ⊆ U) (e : Packed I.f r.d (z.labels r) P) :
    Carries I.f (H).d b (insert tip P) := by
  have inside : (H).d.inside b = insert tip U := w.ins.inside
  refine ⟨by rw [inside]; exact insert_subset_insert _ s,mem_insert_self ..,?_,?_⟩
  · have pair := paired_two (m := I.f.mate) w.ins.ne rfl (w.tree.lam.ok.inv b)
    rw [show insert b (insert tip P) = ({b,tip} : Finset V) ∪ P by grind]
    exact pair.union e.paired
  · intro k hk ne
    have h := z.label_sub _ (w.desc hk)
    rw [w.inside hk] at ne
    obtain ⟨i,hi⟩ := ne
    obtain ⟨ri,ki⟩ := mem_inter.mp hi
    have m := w.ins.lt (w.tree.toOrdinary.body h ki)
    apply mem_insert_of_mem
    exact e.covers _ (w.desc hk) ⟨i,mem_inter.mpr ⟨(mem_insert.mp ri).resolve_left m,ki⟩⟩

theorem cap (hk : k ∈ J) (e : Legal (H).d (H).A ((H).d.below b) S m)
    (part : P = S ∩ t.enter r.d k) : (ports P m).card ≤ 1 := by
  rw [part,Wood.enter]
  split
  · rename_i hv
    have kc := w.child hk
    rw [← w.inside kc]
    exact e.cap _ kc (by rw [w.price kc]; exact w.tree.pos_rev hv)
  exact card_le_one.mpr fun _ hi _ hj => by have := ports_subset hi; have := ports_subset hj; grind

theorem attachable (hk : k ∈ J) (eq : t.par k = p) :
    (H).d.Tight (H).A tip (t.ent k) := by
  have s := w.sub hk
  rw [w.copy (w.area hk (w.tree.inlet_in s (w.tree.parent _ s).entry)),← eq]
  exact (w.tree.parent _ s).edge

theorem tip_seal (hk : k ∈ J) (eq : t.par k = p) (s : P ⊆ U)
    (ap : Apart r.d (z.labels r) (t.base k) P)
    (d0 : Disjoint (t.enter r.d k) P)
    (n : tip ∉ L) (no : ∀ i ∈ P, ¬r.d.Tight r.A p i) :
    Seal (H).d (H).A ((H).d.below b) ({tip} ∪ t.base k) P L := by
  have ks := w.sub hk
  have sub := (w.tree.base_area ks).trans (w.area hk)
  have kt := w.tree.base_sub ks
  have t0 : tip ∉ t.enter r.d k :=
    fun e => w.no_tip (w.area hk (Wood.enter_in ks _ e))
  apply Seal.pair w.ins.alt (Firm.point _ _ _ {tip} tip)
    (w.firm sub (w.tree.base_firm ks)) (w.tip_apart sub)
    ((w.tip_apart s).join (w.apart ap)) (w.attachable hk eq)
  · intro m _; exact ports_subset
  · intro m accept ht
    obtain ⟨e,_,v,g⟩ := accept.escapes
      (show ({tip} : Finset V) ⊆ {tip} ∪ t.base k ∪ P by grind) ht n
    have off : m tip ∉ P := fun h => no _ h ((w.copy (s h)).mp g)
    have mt : m tip ∈ t.base k := by grind
    have esc : m tip ∈ ports (t.base k) m := mem_ports.mpr
      ⟨mt,Or.inr (by rw [v]; exact fun h => t0 (kt h))⟩
    have cnt := w.cap hk accept.toLegal (show t.base k = _ ∩ t.enter r.d k by grind)
    refine ⟨mt,?_⟩
    rw [port_unique cnt esc,singleton_subset_iff]
    exact w.tree.enter_key ks (w.tree.base_area ks mt) (by rw [eq]; exact (w.copy (sub mt)).mp g)

end LDMI.Gather
