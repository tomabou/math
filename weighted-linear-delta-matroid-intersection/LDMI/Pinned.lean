import LDMI.Stopped

/-! A fixed hole produces a regular paid minor. At a positive cut
containing the hole, parity forces a competing matching to stay inside.
There is no comparison of entire matchings in the algorithm. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {z : Site V} {x y i j k h u v : V} {d : Dual V W} {A : Mat V K}
  {m n : V → V} {P S J L T : Finset V}
set_option linter.unusedSectionVars false

theorem erase_ports (p : Paired m (P.erase x)) (T : Finset V) :
    ports (P.erase x ∩ T) m = (ports (P ∩ T) m).erase x := by
  ext i
  by_cases he : i ∈ P.erase x
  · have e := p.mem he; grind
  grind

theorem pinned_rival (a : OpenRoute d A J x ⟨P,m⟩) (sub : J ⊆ d.cuts)
    (b : d.TM A (P.erase x) n) :
    ∃ g, Accept d A J P {x} g ∧ ∀ i ∈ P.erase x, g i = n i := by
  let g := Function.update n x x
  have eq : ∀ i ∈ P.erase x, g i = n i :=
    fun _ hi => Function.update_of_ne (mem_erase.mp hi).1 ..
  have pm := b.1.congr eq
  have hx : x ∈ P := a.mem
  have hole : g x = x := Function.update_self ..
  have u : PartialM (d.Tight A) P g := by
    constructor
    · intro i hi _ ne
      exact pm.edge (mem_erase.mpr ⟨by grind,hi⟩)
    intro i hi _ ne
    exact pm.inv (mem_erase.mpr ⟨by grind,hi⟩)
  refine ⟨g,⟨⟨u,?_⟩,(one_port pm.toPaired (mem_ports.mpr ⟨hx,.inl hole⟩)).subset⟩,eq⟩
  intro k hk pos
  have e : (ports (P.erase x ∩ d.inside k) g).card ≤ 1 := by
    rw [ports_eq (fun i hi => eq i (mem_inter.mp hi).1)]; exact b.2 k (sub hk) pos
  rw [erase_ports pm.toPaired] at e
  by_cases he : x ∈ ports (P ∩ d.inside k) g
  · have nt := ports_subset he
    have p := (u.restrict (inter_subset_left (s₂ := d.inside k))).parity
    have q := (a.legal.partialM.restrict (inter_subset_left (s₂ := d.inside k))).parity
    have m0 : (ports (P ∩ d.inside k) m).card = 1 := a.sharp k hk ⟨x,nt⟩
    change (ports (P ∩ d.inside k) m).card % 2 = (P ∩ d.inside k).card % 2 at q
    rw [card_erase_of_mem he] at e
    omega
  rwa [erase_eq_of_notMem he] at e

namespace Focus
variable (a : Focus I r z)
include a

theorem thin_full (sub : P ⊆ z.room r I.f) (p : Paired m P)
    (h : ∀ k ∈ z.labels r, 0 < r.d.q k → (ports (P ∩ r.d.inside k) m).card ≤ 1) :
    r.d.Thin P m := by
  intro k hk hp
  by_cases g : k ∈ z.labels r
  · exact h _ g hp
  by_cases s : k ∈ z.sky r
  · rw [inter_eq_left.mpr (sub.trans (a.sky_room s)),no_ports p,card_empty]; decide
  have u := (a.off hk s g).symm.mono sub (r.d.under k)
  rw [disjoint_iff_inter_eq_empty.mp u]; simp [ports]

theorem pinned (sub : P ⊆ z.room r I.f) (f : Firm r.d r.A (z.labels r) P x {x}) :
    r.d.Paid r.A (P.erase x) := by
  obtain ⟨m,h⟩ := f
  have ht : r.d.TM r.A (P.erase x) m := by
    have pair : Paired m (P.erase x) := h.pm.toPaired
    refine ⟨h.pm,a.thin_full ((erase_subset ..).trans sub) pair ?_⟩
    intro k hk hp
    rw [erase_ports pair]
    exact (card_le_card (erase_subset ..)).trans (h.legal.cap k hk hp)
  have lv := ((erase_subset x P).trans sub).trans a.room_live
  refine ⟨Rigid.reg (ht.rigid a.valid lv ?_) a.alt,ht.eq a.valid lv⟩
  intro n hn i hi
  obtain ⟨g,e,eq⟩ := pinned_rival h.toOpenRoute (z.label_sub _) hn
  exact (eq i hi).symm.trans ((h.force g e.toLegal e.holes).2 i hi)

end Focus

theorem Ordinary.complete_aux (a : Ordinary I r) (sub : J ⊆ r.d.cuts)
    (lv : P ⊆ r.live I.f)
    (off : ∀ k ∈ J, Disjoint P (r.d.bag k)) :
    Reg r.A (I.f.aux J ∪ P) ↔ Reg r.A P := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    by_cases ne : J.Nonempty
    · obtain ⟨b,hb,one⟩ := a.lam.aux_first sub ne
      have eb := a.alt.flip (a.norm.edge b (sub hb))
      have x := mem_union_left P (I.f.aux_tip hb)
      have y := mem_union_left P (I.f.aux_bud hb)
      have leg := union_subset ((I.f.aux_mono sub).trans a.aux_live) lv
      have h : ∀ j ∈ I.f.aux J ∪ P, Edge r.A (I.f.mate b) j → j = b := by
        intro j hj he
        by_contra hne
        apply he
        apply a.norm.tip b (sub hb) j (leg hj) _ hne
        intro m
        rcases mem_union.mp hj with g|g
        · exact a.alt.ne he (one _ g m).symm
        exact disjoint_left.mp (off _ hb) g (r.d.under b m)
      rw [reg_leaf a.alt x y eb h]
      have e : Disjoint P {I.f.mate b,b} :=
        (off b hb).mono_right (insert_subset (r.d.under b (a.lam.tip (sub hb)))
          (singleton_subset_iff.mpr (r.d.center _)))
      rw [show (I.f.aux J ∪ P) \ {I.f.mate b,b} = I.f.aux (J.erase b) ∪ P by
        rw [← sdiff_singleton_eq_erase, a.lam.ok.aux_sdiff (sub.trans a.lam.bank)
          (singleton_subset_iff.mpr (a.lam.bank (sub hb)))]
        simp only [Frame.aux,image_singleton]; ext; grind]
      exact ih _ (erase_ssubset hb) ((erase_subset ..).trans sub)
        (fun _ hk => off _ (mem_erase.mp hk).2)
    · simp [not_nonempty_iff_eq_empty.mp ne]

end LDMI
