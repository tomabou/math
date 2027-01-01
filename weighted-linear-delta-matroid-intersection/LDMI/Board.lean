import LDMI.Mirror

/-! Inductive invariant of the sequence of edge subdivisions. The
equality of value and tax is a scalar certificate for all matchings,
so the inductive step need not count crossings edge by edge. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {f : Frame V} {d : Dual V W} {c m : V → V} {A : Mat V K}
  {x y i j k h b : V} {P Q J L : Finset V}
set_option linter.unusedSectionVars false

def Dual.pos (d : Dual V W) := d.cuts.filter fun i => 0 < d.q i

@[simp] theorem Dual.mem_pos : i ∈ d.pos ↔ i ∈ d.cuts ∧ 0 < d.q i := mem_filter
theorem Dual.pos_sub (d : Dual V W) : d.pos ⊆ d.cuts := filter_subset _ _

theorem Dual.TM.closed (g : d.TM A P m) (hh : h ∈ d.pos)
    (even : (P ∩ d.inside h).card % 2 ≠ 1) : Paired m (P ∩ d.inside h) := by
  obtain ⟨hk,pos⟩ := mem_pos.mp hh
  have h1 := g.2 _ hk pos
  have h2 := g.1.toPaired.cut_parity (show P ∩ d.inside h ⊆ P from inter_subset_left)
  have e : ports (P ∩ d.inside h) m = ∅ := card_eq_zero.mp (by omega)
  simpa [e] using g.1.toPaired.inner (show P ∩ d.inside h ⊆ P from inter_subset_left)

theorem Dual.TM.one (g : d.TM A P m) (hh : h ∈ d.pos)
    (odd : (P ∩ d.inside h).card % 2 = 1) : (ports (P ∩ d.inside h) m).card = 1 := by
  obtain ⟨hk,pos⟩ := mem_pos.mp hh
  have h1 := g.2 _ hk pos
  have h2 := g.1.toPaired.cut_parity (show P ∩ d.inside h ⊆ P from inter_subset_left)
  omega

theorem Boost.parity (g : Boost I r P) (hh : h ∈ r.d.cuts) :
    (P ∩ r.d.inside h).card % 2 = 1 ↔ h ∈ P := by
  rw [← g.hit hh]
  constructor
  · intro e; apply card_pos.mp; omega
  · intro ne
    obtain ⟨m,rig,a,_⟩ := g.rigid
    rw [← rig.1.toPaired.cut_parity inter_subset_left,a _ hh ne]

structure Wide (V K W : Type*) where
  A : Mat V K
  a : V → W
  m : V → V

def State.first (r : State V K W) (m : V → V) : Wide V K W := ⟨r.A,r.d.a,m⟩

structure Board (I : Problem V K W) (r : State V K W) (P : Finset V) (c : V → V)
    (J : Finset V) (u : Wide V K W) : Prop extends Prepared I r P where
  mir : Mirror I.f c
  part : J ⊆ r.d.pos ∩ P
  alt : Alt u.A
  valid : (r.d.lifted I.f c u.a).Valid u.A (I.f.wide c (r.live I.f) J)
  fixed : ∀ i ∈ r.live I.f, ∀ j ∈ r.live I.f, u.A i j = r.A i j
  price : ∀ i ∈ r.live I.f, u.a i = r.d.a i
  clone : ∀ k ∈ J, u.a (c k) + u.a (c (I.f.mate k)) = -r.d.q k
  zero : ∀ k ∈ r.d.cuts, k ∉ P → ∀ i ∈ I.f.wide c P J, u.A (I.f.mate k) i = 0
  unique : Rigid (Edge u.A) (I.f.wide c P J) u.m
  eq : (r.d.lifted I.f c u.a).value (I.f.wide c P J) =
    (r.d.lifted I.f c u.a).tax (I.f.wide c P J)
  parity : ∀ k ∈ r.d.cuts, ((I.f.wide c P J) ∩ r.d.wing I.f c k).card % 2 = 1 ↔
    k ∈ P ∧ k ∉ J

theorem Prepared.first (g : Prepared I r P) (e : Mirror I.f c)
    (hm : Rigid (Edge r.A) P m) : Board I r P c ∅ (r.first m) := by
  refine ⟨g,e,empty_subset _,g.old.alt,?_,fun _ _ _ _ => rfl,fun _ _ => rfl,
    by simp,?_,by rw [Frame.wide_empty]; exact hm,?_,?_⟩
  · rw [Frame.wide_empty]
    refine ⟨g.old.valid.pos,?_⟩
    intro x hx y hy xy
    rw [Dual.lifted_distance,g.old.source hx,g.old.source hy]
    exact g.old.valid.edge _ hx _ hy xy
  · rw [Frame.wide_empty]
    intro k hk n i hi
    apply g.old.tip_zero hk (g.sub hi)
    intro t
    rcases Dual.mem_bag.mp t with h|h
    · exact n (h ▸ hi)
    exact n ((g.hit hk).mp ⟨_,mem_inter.mpr ⟨hi,h⟩⟩)
  · rw [Frame.wide_empty]
    refine g.paid.2.trans ?_
    unfold Dual.tax
    exact sum_congr rfl fun k _ => by simp [Dual.lifted,g.old.inter_wing g.sub]
  · intro k hk
    simp [g.old.inter_wing g.sub,g.toBoost.parity hk]

namespace Board
variable {u : Wide V K W} (a : Board I r P c J u)
include a

theorem bank : J ⊆ I.f.bank := a.part.trans (inter_subset_left.trans
  (r.d.pos_sub.trans a.old.lam.bank))

theorem large : I.f.wide c P J ⊆ I.f.wide c (r.live I.f) J :=
  I.f.wide_mono c a.sub (Subset.refl _)

theorem tight : (r.d.lifted I.f c u.a).TM u.A (I.f.wide c P J) u.m :=
  (a.valid.eq_iff a.large a.unique.1).mp a.eq

theorem reg : Reg u.A (I.f.wide c P J) := a.unique.reg a.alt

theorem parity_one (hb : b ∈ r.d.pos) (hp : b ∈ P) (n : b ∉ J) :
    (ports (I.f.wide c P J ∩ r.d.wing I.f c b) u.m).card = 1 :=
  a.tight.one (h := b) hb ((a.parity _ (r.d.pos_sub hb)).mpr ⟨hp,n⟩)

theorem new_b (hb : b ∈ r.d.cuts) (n : b ∉ J) :
    c b ∉ I.f.wide c (r.live I.f) J := by
  have h := a.old.lam.bank hb
  rwa [a.mir.wide_copy a.old.space (I.f.aux_bud h),a.old.lam.ok.bud h a.bank]

theorem new_t (hb : b ∈ r.d.cuts) (n : b ∉ J) :
    c (I.f.mate b) ∉ I.f.wide c (r.live I.f) J := by
  have h := a.old.lam.bank hb
  rwa [a.mir.wide_copy a.old.space (I.f.aux_tip h),a.old.lam.ok.tip h a.bank]

end Board

end LDMI
