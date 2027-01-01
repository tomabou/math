import LDMI.Locate

/-! Equal parents are possible at the two first blocks. An exposed point
in the opposite inlet would force an impossible ordering of the two
selected entries and the two local ports. -/
open Finset
namespace LDMI.Turn
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {z : Site V} {x y i j k h a b u v : V} {t : Wood V} {m : V → V}
  {J L R P Q S T X : Finset V}
set_option linter.unusedSectionVars false

variable (c : Turn I r z t J a b u v h k L R P Q)
include c
local notation "U" => r.d.group J
local notation "H" => t.combine r z I.f J a b
local notation "tip" => I.f.mate b
local notation "D" => t.remainder I.f b h P Q

theorem tip_target (o : InEnd I.f r.d t k T)
    (e : Accept (H).d (H).A ((H).d.below b) (T ∪ D) (t.allowed J a x) m)
    (eq : ports (t.base h) m = {i}) (hi : i ∈ ports (T ∪ D) m) :
    ∃ y ∈ T, ports T m = {y} ∧ r.d.Tight r.A (t.par a) y := by
  have tl : tip ∈ T ∪ D := by simp [Wood.remainder]
  obtain ⟨ht,ne,inv,ed,no⟩ := e.partialM.nonport tl (fun g => c.allow_tip x (e.holes g))
  have nb : m tip ∉ t.base h := by
    intro g
    have p : m tip ∈ ports (t.base h) m :=
      mem_ports.mpr ⟨g,Or.inr (by rw [inv]; exact fun n => c.no_tip (c.subBase n))⟩
    rw [eq,mem_singleton] at p
    exact no (p.symm ▸ hi)
  have np : m tip ∉ P ∪ Q :=
    fun g => c.no_lines g ((c.copy (c.subBoth g)).mp ed)
  have v0 : m tip ∈ T := by unfold Wood.remainder at ht; grind
  refine ⟨_,v0,port_unique (c.term_cap o e.toLegal) ?_,(c.copy (c.subIn o v0)).mp ed⟩
  exact mem_ports.mpr ⟨v0,Or.inr (by rw [inv]; exact fun n => c.no_tip (c.subIn o n))⟩

theorem base_legal (o : InEnd I.f r.d t k T)
    (e : Legal (H).d (H).A ((H).d.below b) (T ∪ D) m) :
    Legal (H).d (H).A ((H).d.below b) (t.base h) m := by
  have v0 := e.other (c.independent.left o.sub)
  exact (v0.part ((c.tip_apart c.subBoth).join
    (c.apart (c.left_free.left (c.tree.base_sub c.seenL))))).other (c.tip_apart c.subBase)

theorem untangle (hx : x ∈ t.inlet k) (nx : x ≠ t.ent a) (eq : t.par k = t.par a)
    (o : InEnd I.f r.d t k T) (f : Firm r.d r.A (z.labels r) T x ((t.input k).suffix x))
    (e : Accept (H).d (H).A ((H).d.below b) (T ∪ D) (t.allowed J a x) m)
    (hi : i ∈ ports (T ∪ D) m) (hb : i ∈ t.base h) : False := by
  have a0 := e.holes hi
  obtain ⟨g,n⟩ := Wood.mem_allowed.mp a0
  have ky := c.keys_input c.headL (c.tree.base_sub c.seenL hb) g
  have cut := port_unique (c.tip_cap o e.toLegal)
    (port_mono (show t.base h ⊆ T ∪ D by unfold Wood.remainder; grind) hb hi)
  rcases c.tied c.headR c.headL c.ne (eq.trans c.start.symm) hx ky nx (mem_erase.mp g).1 n with p|p
  · obtain ⟨y,hy,pm,ed⟩ := c.tip_target o e cut hi
    have en := c.tree.enter_key c.seenR (Wood.enter_in c.seenR _ (o.sub hy)) (by rwa [eq])
    obtain ⟨iy,ny⟩ := Menu.mem_suffix.mp en
    have ord := c.tree.in_order c.seenR
    have xy := ord.trans_le hx (c.tree.parent _ c.seenR).entry iy p ny
    have l := (c.firm (c.subIn o) f).force (m := m)
      ⟨e.toLegal.part (c.independent.left o.sub),
        pm.subset.trans (singleton_subset_iff.mpr (Menu.mem_suffix.mpr ⟨iy,ord.asymm hx iy xy⟩))⟩
    have : y = x := singleton_injective (pm.symm.trans l)
    exact ord.irrefl _ hx (by rwa [this] at xy)
  have ord := c.tree.in_order c.seenL
  have g0 := (c.firm c.subBase (c.tree.base_firm c.seenL)).force (m := m)
    ⟨c.base_legal o e.toLegal,cut.subset.trans (singleton_subset_iff.mpr
      (Menu.mem_suffix.mpr ⟨ky,ord.asymm (c.tree.parent _ c.seenL).entry ky p⟩))⟩
  have : i = t.ent h := singleton_injective (cut.symm.trans g0)
  exact ord.irrefl _ ky (by rwa [← this] at p)

theorem in_key (hx : x ∈ t.inlet k) (nx : x ≠ t.ent a) :
    Firm (H).d (H).A ((H).d.below b) (t.takeIn k x ∪ D) x (t.allowed J a x) := by
  have o := c.tree.in_end hx
  have f := c.tree.in_firm c.seenR hx
  have key : x ∈ t.newKeys J a :=
    mem_erase.mpr ⟨nx,mem_union_right _ (c.inlet c.headR hx)⟩
  apply c.finish o f (c.self key) (Menu.self (c.tree.in_order c.seenR) hx)
    (fun _ hi => c.allow_enter c.headR hx (o.sub hi))
  intro m e
  rcases c.early k c.headR with eq|lt
  · intro i hi
    refine (mem_union.mp (ports_subset hi)).resolve_right fun g => ?_
    have u0 := e.holes hi
    rcases mem_union.mp g with p|p
    · rcases mem_union.mp p with he|he
      · rw [mem_singleton] at he; exact c.allow_tip x (he ▸ u0)
      exact c.untangle hx nx eq.symm o f e hi he
    rcases mem_union.mp p with he|he
    · exact c.after c.left (c.tree.end_out c.actL) c.headR hx c.headL (c.start.trans eq) he u0
    exact c.after c.right (c.tree.end_out c.actR) c.headR hx c.headR rfl he u0
  exact c.later_ports hx o lt e

end LDMI.Turn
