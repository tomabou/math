import Rank2.Internal.Anchor

/-! The remaining induced path is a two-by-two rectangle of the
bipartite adjacency table across the anchor. The algorithm needs
only one maximal row under strict inclusion. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star

variable {m : ℕ} {K : Type} [Field K] {W : Cells m K}
    {V : Set (Fin m)} {v i j a b d w : Fin m}

def below (W : Cells m K) (V : Set (Fin m)) (v a : Fin m) :=
  {x | x ∈ side W V v false ∧ Color W true a x}

def MaxRow (W : Cells m K) (V : Set (Fin m)) (v a : Fin m) :=
  a ∈ side W V v true ∧ ∀ b ∈ side W V v true,
    below W V v a ⊆ below W V v b → below W V v b ⊆ below W V v a

namespace Plain

theorem missing (h : Plain W V v) (hg : Anchor W V v) (ha : a ∈ side W V v true) :
    ∃ d ∈ side W V v false, ¬Color W true a d := by
  by_contra! hn
  let S := {x | x ∈ side W V v true ∧ ∀ d ∈ side W V v false, Color W true x d}
  have hs : S ⊆ V := fun _ hx => hx.1.1
  have hv : v ∉ S := fun hv => hv.1.2.ne (hg.scalar _ hg.root) rfl
  have he : Stable (Color W false) V S := by
    intro x hx y hy hh
    have hnr : ¬Color W true x y := hh.excludes (hg.proper _ (hs hx) _ hy)
    have hyv : y ≠ v := by rintro rfl; exact hnr hx.1.2.rev
    have hy' : y ∈ side W V v true := by
      by_contra hc
      exact hnr (hx.2 y (hg.other hy hyv hc))
    refine ⟨hy',?_⟩
    intro d hd
    by_contra hd'
    exact h true x y d ⟨hx.1,hy',hd,hnr,(hx.2 d hd).rev,fun he => hd' he.rev⟩
  exact hv (by rw [hg.spans false S hs ⟨a,ha,hn⟩ he]; exact hg.root)

theorem present (h : Plain W V v) (hg : Anchor W V v) (hd : d ∈ side W V v false) :
    ∃ b ∈ side W V v true, Color W true b d := by
  by_contra! hn
  let S := {x | x ∈ side W V v false ∧ ∀ b ∈ side W V v true, ¬Color W true b x}
  have hs : S ⊆ V := fun _ hx => hx.1.1
  have hv : v ∉ S := fun hv => hv.1.2.ne (hg.scalar _ hg.root) rfl
  have he : Stable (Color W true) V S := by
    intro x hx y hy hh
    have hyv : y ≠ v := by
      rintro rfl
      exact hx.1.2.excludes (hg.proper _ hg.root _ hx.1.1) hh.rev
    have hy' : y ∈ side W V v false := by
      by_contra hc
      exact hx.2 _ (hg.other hy hyv hc) hh.rev
    refine ⟨hy',?_⟩
    intro b hb hb'
    exact h false y x b ⟨hy',hx.1,hb,hh.rev,hb',hx.2 _ hb⟩
  exact hv (by rw [hg.spans true S hs ⟨d,hd,hn⟩ he]; exact hg.root)

theorem rectangle (h : Plain W V v) (hg : Anchor W V v)
    (ha : a ∈ side W V v true) (hb : b ∈ side W V v true)
    (hd : d ∈ side W V v false) (hw : w ∈ side W V v false)
    (had : ¬Color W true a d) (hbd : Color W true b d)
    (hbw : ¬Color W true b w) (haw : Color W true a w) :
    Four W V d b a w := by
  have hab : Color W true a b := by
    by_contra hn
    exact h true a b w ⟨ha,hb,hw,hn,haw.rev,fun he => hbw he.rev⟩
  have hdw : ¬Color W true d w := fun hn =>
    h false d w b ⟨hd,hw,hb,hn,hbd,hbw⟩
  have hn := hg.apart hd hb hbd hbw
  have he : Color W false d w := hg.cross hd.1 hw.1 hn hdw
  exact ⟨hd.1,hb.1,ha.1,hw.1,⟨hbd.rev,hab,haw,(hg.path_blue ha hd had).rev,he,
    hg.path_blue hb hw hbw⟩,hg.disjoint hd hb,hn⟩

end Plain

theorem MaxRow.diff (h : MaxRow W V v a)
    (hb : b ∈ side W V v true) (hd : d ∈ side W V v false)
    (had : ¬Color W true a d) (hbd : Color W true b d) :
    ∃ w ∈ side W V v false, ¬Color W true b w ∧ Color W true a w := by
  by_contra! hn
  have hs : below W V v a ⊆ below W V v b := by
    intro w hw
    exact ⟨hw.1,by by_contra hh; exact hn w hw.1 hh hw.2⟩
  exact had (h.2 b hb hs (show d ∈ below W V v b from ⟨hd,hbd⟩)).2

theorem Four.spec {i j p q : Fin m} (h : Four W V d b a w) (hg : BothColors W V)
    (hi : i ∈ V) (hj : j ∈ V) (hp : p ∈ V) (hq : q ∈ V)
    (hr : Outer W V true i j) (hc : Outer W V false p q) (he : Spec W d b d w) :
    Spec W i j p q := by
  have hs : Seeds W i j p q :=
    ⟨hr.1,hc.1,hg.proper _ hi _ hj,hg.proper _ hp _ hq⟩
  exact hs.switch (hg.orbit hi hj h.one h.two hr ⟨h.path.ij,h.red⟩)
    (hg.orbit hp hq h.one h.four hc ⟨h.path.iq,h.blue⟩) he

end Rank2.Internal.Star
