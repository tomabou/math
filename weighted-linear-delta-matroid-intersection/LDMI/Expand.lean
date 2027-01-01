import LDMI.Trim

/-! Expansion at zero price. The current matrix may have changed since
the flower was created. No inverse hypothesis on its history is used. -/

open Finset
open scoped symmDiff
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W]
  {I : Problem V K W} {r : State V K W} {b k i j x y : V}
set_option linter.unusedSectionVars false

def State.expand (r : State V K W) (f : Frame V) (b : V) : State V K W :=
  {r with d := r.d.trim f (r.d.cuts.erase b), A := pivot r.A b (f.mate b)}

structure Expand (I : Problem V K W) (r : State V K W) (b : V) : Prop where
  old : Ordinary I r
  cut : b ∈ r.d.cuts
  zero : r.d.q b = 0

namespace Expand
variable (e : Expand I r b)
include e
local notation "s" => r.expand I.f b
local notation "t" => I.f.mate b

theorem alt : Alt (s).A := e.old.alt.pivot ..
theorem lam : Lam I.f (s).d := e.old.lam.trim (erase_subset ..)

theorem live : (s).live I.f = r.live I.f \ {b,t} := by
  have h := e.old.lam.live_trim (erase_subset b r.d.cuts) e.old.req
  rw [Dual.sub_erase e.cut,Frame.aux_singleton] at h
  exact h

theorem was (hi : i ∈ (s).live I.f) : i ∈ r.live I.f :=
  (mem_sdiff.mp (e.live ▸ hi : i ∈ r.live I.f \ {b,t})).1

theorem left (hi : i ∈ (s).live I.f) : i ≠ b := by rw [e.live] at hi; grind
theorem right (hi : i ∈ (s).live I.f) : i ≠ t := by rw [e.live] at hi; grind

theorem inside (k : V) : (s).d.inside k = r.d.inside k \ {b,t} :=
  e.old.lam.erase_inside e.cut k

theorem before (hi : i ∈ (s).d.inside k) : i ∈ r.d.inside k := by
  rw [e.inside] at hi; exact (mem_sdiff.mp hi).1

theorem right_iff (hi : i ∈ (s).live I.f) : i ∈ (s).d.inside k ↔ i ∈ r.d.inside k := by
  rw [e.inside]; rw [e.live] at hi; grind

theorem bag (hk : k ∈ (s).d.cuts) : (s).d.bag k ⊆ (s).live I.f :=
  (e.lam.sub k hk).trans subset_union_left

theorem body (hk : k ∈ (s).d.cuts) : (s).d.inside k ⊆ (s).live I.f :=
  ((s).d.under k).trans (e.bag hk)

theorem dist (hi : i ∈ (s).live I.f) (hj : j ∈ (s).live I.f) :
    (s).d.distance i j = r.d.distance i j := by
  rw [e.live] at hi hj
  refine Dual.trim_dist (erase_subset ..) ?_ ?_ ?_
  · intro k hk nk
    have : k = b := by grind
    exact this.symm ▸ e.zero
  · rw [Dual.sub_erase e.cut,Frame.aux_singleton]; exact (mem_sdiff.mp hi).2
  · rw [Dual.sub_erase e.cut,Frame.aux_singleton]; exact (mem_sdiff.mp hj).2

theorem entry (hi : i ∈ (s).live I.f) (hj : j ∈ (s).live I.f) :
    (s).A i j = r.A i j + (r.A i t * r.A j b - r.A i b * r.A j t) * (r.A b t)⁻¹ := by
  simp [State.expand,pivot,col,basis,e.left hi,e.left hj,e.right hi,e.right hj]

theorem fixed (hi : i ∈ (s).live I.f) (hj : j ∈ (s).live I.f)
    (n : r.A i b = 0) (m : r.A i t = 0) : (s).A i j = r.A i j := by
  rw [e.entry hi hj]; simp [n,m]

theorem outside (hi : i ∈ (s).live I.f) (hn : i ∉ r.d.inside b) : r.A i t = 0 :=
  e.old.alt.rev (e.old.norm.tip b e.cut i (e.was hi) hn (e.left hi))

theorem within (hi : i ∈ (s).live I.f) (hn : i ∈ r.d.inside b) : r.A i b = 0 :=
  e.old.alt.rev (e.old.norm.bud b e.cut i hn (e.right hi))

theorem same (hi : i ∈ (s).live I.f) (hj : j ∈ (s).live I.f)
    (h : i ∈ r.d.inside b ↔ j ∈ r.d.inside b) : (s).A i j = r.A i j := by
  rw [e.entry hi hj]
  by_cases ni : i ∈ r.d.inside b
  · simp [e.within hi ni,e.within hj (h.mp ni)]
  · simp [e.outside hi ni,e.outside hj (h.not.mp ni)]

theorem cross (hi : i ∈ (s).live I.f) (hj : j ∈ (s).live I.f)
    (ni : i ∉ r.d.inside b) (_nj : j ∈ r.d.inside b) :
    (s).A i j = r.A i j + r.A i b * r.A t j / r.A b t := by
  rw [e.entry hi hj,e.outside hi ni,e.old.alt.skew j t]; ring

theorem cross_ok (hi : i ∈ (s).live I.f) (hj : j ∈ (s).live I.f)
    (ni : i ∉ r.d.inside b) (nj : j ∈ r.d.inside b) (edge : Edge (s).A i j) :
    r.d.distance i j ≤ r.d.a i + r.d.a j := by
  by_cases he : Edge r.A i j
  · exact e.old.valid.edge i (e.was hi) j (e.was hj) he
  have n : r.A i b ≠ 0 ∧ r.A t j ≠ 0 := by
    by_contra h
    have z : r.A i b * r.A t j = 0 := by rw [mul_eq_zero]; tauto
    exact edge (by rw [e.cross hi hj ni nj,z,zero_div,add_zero]; exact not_not.mp he)
  have u := e.old.valid.edge _ (e.was hi) _ (e.old.bud_live e.cut) n.1
  have v := e.old.valid.edge _ (e.old.tip_live e.cut) _ (e.was hj) n.2
  rw [e.old.lam.bud_path e.cut ni nj,e.old.lam.tip_path e.cut nj]
  linarith only [u,v,e.old.bal.bud b e.cut,e.zero]

theorem valid : (s).d.Valid (s).A ((s).live I.f) := by
  refine ⟨fun h hh => e.old.valid.pos h (mem_erase.mp hh).2,?_⟩
  intro i hi j hj he
  rw [e.dist hi hj]
  by_cases h : i ∈ r.d.inside b ↔ j ∈ r.d.inside b
  · rw [Edge,e.same hi hj h] at he
    exact e.old.valid.edge _ (e.was hi) _ (e.was hj) he
  by_cases ni : i ∈ r.d.inside b
  · rw [r.d.symm,add_comm]
    exact e.cross_ok hj hi (fun m => h (iff_of_true ni m)) ni (e.alt.flip he)
  exact e.cross_ok hi hj ni (by tauto) he

theorem oldcut (hk : k ∈ (s).d.cuts) : k ∈ r.d.cuts := (mem_erase.mp hk).2
theorem diff (hk : k ∈ (s).d.cuts) : b ≠ k := (mem_erase.mp hk).1.symm

theorem same_bag (hk : k ∈ (s).d.cuts) (hn : b ∉ r.d.inside k)
    (hi : i ∈ (s).d.bag k) (hj : j ∈ (s).d.bag k) : (s).A i j = r.A i j := by
  apply e.same (e.bag hk hi) (e.bag hk hj)
  have p : (s).d.bag k ⊆ r.d.bag k := by
    intro z hz
    exact Dual.mem_bag.mpr ((Dual.mem_bag.mp hz).imp_right e.before)
  rcases e.old.lam.nest b e.cut k (e.oldcut hk) (e.diff hk) with u|u|u
  · exact False.elim (hn (u (r.d.center b)))
  · exact iff_of_true (u (p hi)) (u (p hj))
  · exact iff_of_false (fun h => disjoint_left.mp u (r.d.under b h) (p hi))
      (fun h => disjoint_left.mp u (r.d.under b h) (p hj))

theorem closed (hk : k ∈ (s).d.cuts) (hn : b ∉ r.d.inside k)
    (hi : i ∈ (s).d.inside k) (cl : ∀ z ∈ r.live I.f, z ∉ r.d.bag k → r.A i z = 0)
    (hj : j ∈ (s).live I.f) : (s).A i j = r.A i j := by
  have n : b ∉ r.d.bag k := by simp [e.diff hk,hn]
  have m : t ∉ r.d.bag k := by
    intro m
    have p := (e.old.lam.paired _ (e.oldcut hk)).mem m
    rw [e.old.lam.ok.inv] at p; exact n p
  exact e.fixed (e.body hk hi) hj (cl _ (e.old.bud_live e.cut) n)
    (cl _ (e.old.tip_live e.cut) m)

theorem bud (hk : k ∈ (s).d.cuts) (hi : i ∈ (s).d.inside k) :
    (s).A k i = r.A k i := by
  have c := (s).d.center k
  by_cases hb : b ∈ r.d.inside k
  · have n : k ∉ r.d.inside b :=
      fun h => e.old.lam.out k (e.oldcut hk) (e.old.lam.trans (e.oldcut hk) e.cut hb h)
    have ne : b ≠ I.f.mate k := fun he =>
      e.old.lam.ok.tag (e.old.lam.bank (e.oldcut hk)) (he ▸ e.old.lam.bank e.cut)
    exact e.fixed (e.bag hk c) (e.body hk hi) (e.old.norm.bud k (e.oldcut hk) b hb ne)
      (e.outside (e.bag hk c) n)
  exact e.same_bag hk hb c ((s).d.under k hi)

theorem norm : Normal I.f (s).d (s).A ((s).live I.f) := by
  refine ⟨?_,?_,?_⟩
  · intro k hk
    rw [Edge,e.bud hk (e.lam.tip hk)]
    exact e.old.norm.edge _ (e.oldcut hk)
  · intro k hk i hi ni ne
    have h := e.oldcut hk
    have n := (e.right_iff hi).not.mp ni
    rw [← e.old.norm.tip k h i (e.was hi) n ne]
    by_cases hn : b ∈ r.d.inside k
    · have m : I.f.mate k ∉ r.d.inside b := by
        rw [e.old.lam.tip_iff e.cut h]
        exact fun v => e.old.lam.out k h (e.old.lam.trans h e.cut hn (v.resolve_left (e.diff hk).symm))
      exact e.same (e.body hk (e.lam.tip hk)) hi
        (iff_of_false m (fun u => n (e.old.lam.trans h e.cut hn u)))
    exact e.closed hk hn (e.lam.tip hk) (fun _ hl nz => e.old.tip_zero h hl nz) hi
  · intro k hk i hi ne
    rw [e.bud hk hi]
    exact e.old.norm.bud k (e.oldcut hk) i (e.before hi) ne

theorem keeps (hk : k ∈ (s).d.cuts) (n : b ∉ r.d.inside k) : Keeps I.f r s k := by
  have eq : (s).d.inside k = r.d.inside k :=
    e.old.lam.erase_unchanged e.cut (e.oldcut hk) (e.diff hk) n
  refine ⟨eq,e.old.lam.erase_below e.cut (e.oldcut hk) (e.diff hk) n,?_,fun _ _ => id,?_,?_⟩
  · intro z hz
    obtain ⟨hc,he⟩ := Dual.mem_below.mp hz
    exact e.old.lam.erase_unchanged e.cut hc (fun u => n (u.symm ▸ he))
      (fun u => n (e.old.lam.trans (e.oldcut hk) hc he u))
  · rw [← eq]
    intro i hi j hj
    unfold Dual.Tight Edge
    rw [e.dist (e.body hk hi) (e.body hk hj), e.same_bag hk n ((s).d.under k hi) ((s).d.under k hj)]
    rfl
  · intro i hi _ cl j hj nj
    rw [e.closed hk n (eq.symm ▸ hi : i ∈ (s).d.inside k)
      (fun _ hz nz => cl _ hz (fun u => nz (r.d.under k u))) hj]
    exact cl j (e.was hj) nj

theorem repr : Represents I s := by
  intro Z hZ
  have p := pivot_correct e.old.alt (e.old.norm.edge _ e.cut)
  have ha : I.f.aux (s).d.cuts = I.f.aux r.d.cuts \ {b,t} := by
    change I.f.aux (r.d.cuts.erase b) = _
    rw [← sdiff_singleton_eq_erase,e.old.lam.ok.aux_sdiff e.old.lam.bank
      (singleton_subset_iff.mpr (e.old.lam.bank e.cut)),Frame.aux_singleton]
  have hz := e.old.avail.mono_right (show Z ⊆ r.S ∪ I.f.real from hZ)
  have u := I.f.aux_bud e.cut
  have v := I.f.aux_tip e.cut
  refine (p.reg e.old.alt e.alt _).trans ?_
  rw [ha,show ({b,t} : Finset V) ∆ (I.f.aux r.d.cuts \ {b,t} ∪ Z) = I.f.aux r.d.cuts ∪ Z by grind]
  exact e.old.repr _ hZ

theorem ordinary : Ordinary I s :=
  ⟨e.old.good,e.old.req,e.old.choice,e.alt,e.lam,e.repr,e.norm,
   ⟨e.old.bal.pair,fun k hk => e.old.bal.bud k (e.oldcut hk)⟩,e.valid⟩

end Expand
end LDMI
