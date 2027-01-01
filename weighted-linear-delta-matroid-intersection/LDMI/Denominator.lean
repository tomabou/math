import LDMI.Clear

/-! Why the denominators in repair are nonzero and why a previously
cleared tip remains clear. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {x y i j k h b : V} {J : Finset V} {l : V → ℕ}
set_option linter.unusedSectionVars false

namespace Raw
variable (a : Raw I r)
include a

theorem zeros (g : TipClean I r k) (hk : k ∈ r.d.cuts) (hb : b ∈ r.d.cuts)
    (nk : b ≠ k) (off : b ∉ r.d.inside k) :
    r.A (I.f.mate k) b = 0 ∧ r.A (I.f.mate k) (I.f.mate b) = 0 := by
  have n : I.f.mate b ∉ r.d.inside k := by simp [a.lam.tip_iff hk hb,nk,off]
  exact ⟨g.zero _ (a.bud_live hb) off nk,g.zero _ (a.tip_live hb) n (a.tip_nbud hb hk)⟩

theorem out_same (g : TipClean I r k) (hk : k ∈ r.d.cuts) (hb : b ∈ r.d.cuts)
    (nk : b ≠ k) (off : b ∉ r.d.inside k) (j : V) :
    (r.outRow I.f b).A (I.f.mate k) j = r.A (I.f.mate k) j := by
  obtain ⟨u,v⟩ := a.zeros g hk hb nk off
  exact clear_fixed u (Or.inr (a.alt.rev v)) _

theorem in_same (g : TipClean I r k) (e : TipClean I r b) (hk : k ∈ r.d.cuts)
    (hb : b ∈ r.d.cuts) (j : V) :
    (r.inRow I.f b).A (I.f.mate k) j = r.A (I.f.mate k) j := by
  by_cases n : b = k
  · subst k; exact shear_row a.alt (a.in_mix hb).fix _
  by_cases off : b ∈ r.d.inside k
  · have z : k ∉ r.d.inside b := fun m => a.lam.out b hb (a.lam.pack hb hk m (r.d.under _ off))
    have t : I.f.mate k ∉ r.d.inside b := by simp [a.lam.tip_iff hb hk,Ne.symm n,z]
    exact a.in_off hb e (a.tip_live hk) t (a.tip_nbud hk hb) j
  obtain ⟨u,v⟩ := a.zeros g hk hb n off
  exact clear_fixed v (Or.inr (a.alt.rev u)) _

theorem out_earlier (g : TipClean I r k) (hk : k ∈ r.d.cuts) (hb : b ∈ r.d.cuts)
    (s : Schedule r.d l) (e : l k < l b) : TipClean I (r.outRow I.f b) k := by
  have q := a.out_same g hk hb (fun h => e.ne (congrArg l h.symm)) (s.off a.lam hb hk e).1
  refine ⟨?_,fun i hi u v => (q i).trans (g.zero i hi u v)⟩
  exact fun z => g.edge ((a.alt.same (a.out_mix hb).raw.alt (q k).symm).trans z)

theorem in_tip (g : TipClean I r k) (e : TipClean I r b)
    (hk : k ∈ r.d.cuts) (hb : b ∈ r.d.cuts) : TipClean I (r.inRow I.f b) k := by
  have q := a.in_same g e hk hb
  refine ⟨?_,fun i hi u v => (q i).trans (g.zero i hi u v)⟩
  exact fun z => g.edge ((a.alt.same (a.in_mix hb).raw.alt (q k).symm).trans z)

theorem denominator (s : Schedule r.d l) (hb : b ∈ r.d.cuts)
    (sub : J ⊆ r.d.pref l (l b)) (clean : ∀ k ∈ J, TipClean I r k)
    (reg : Reg r.A (I.f.aux (insert b J))) : Edge r.A b (I.f.mate b) := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    have sj := sub.trans (r.d.pref_sub ..)
    by_cases ne : J.Nonempty
    · obtain ⟨k,hk,one⟩ := a.lam.aux_first sj ne
      have cut := sj hk
      have lt := (Dual.mem_pref.mp (sub hk)).2
      have diff : b ≠ k := fun h => lt.ne (congrArg l h.symm)
      have off := s.off a.lam hb cut lt
      have cl := clean k hk
      have legs : insert b J ⊆ r.d.cuts := insert_subset hb sj
      have kk : k ∈ insert b J := mem_insert_of_mem hk
      have only : ∀ i ∈ I.f.aux (insert b J), Edge r.A (I.f.mate k) i → i = k := by
        intro i hi he
        by_contra n
        apply he
        apply cl.zero i (mem_union_left _ (mem_union_right _ (I.f.aux_mono legs hi))) _ n
        intro h
        rw [Frame.aux_insert,mem_insert,mem_insert] at hi
        rcases hi with t|t|hi
        · exact off.1 (t ▸ h)
        · exact off.2 (t ▸ h)
        exact a.alt.ne he (one _ hi h).symm
      rw [reg_leaf a.alt (I.f.aux_tip kk) (I.f.aux_bud kk) (a.alt.flip cl.edge) only] at reg
      have eq : I.f.aux (insert b J) \ {I.f.mate k,k} = I.f.aux (insert b (J.erase k)) := by
        rw [show insert b (J.erase k) = insert b J \ {k} by grind,
          a.lam.ok.aux_sdiff (legs.trans a.lam.bank) (singleton_subset_iff.mpr (a.lam.bank cut)),
          Frame.aux_singleton]
        grind
      rw [eq] at reg
      exact ih _ (erase_ssubset hk) ((erase_subset ..).trans sub)
        (fun _ g => clean _ (mem_erase.mp g).2) reg
    · rw [not_nonempty_iff_eq_empty.mp ne,Frame.aux_insert,Frame.aux_empty] at reg
      exact (reg_two a.alt).mp reg

end Raw

end LDMI
