import Rank2.Internal.Outer

/-! A tournament read from the exterior block labels has no cyclic
triangles. A monochromatic cycle would propagate along a whole
forcing class, even onto the fixed third vertex. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star

variable {m : ℕ} {K : Type} [Field K] {W : Cells m K}
    {V S : Set (Fin m)} {i j k p x y z : Fin m} {u : Bool}
    {R : Fin m → Fin m → Prop}

structure Directed (W : Cells m K) (V : Set (Fin m)) (R : Fin m → Fin m → Prop) : Prop where
  total : ∀ i ∈ V, ∀ j ∈ V, ¬Kin W V i j → (R i j ↔ ¬R j i)
  follows : ∀ i j p, Identical W i j p → (R i p ↔ R j p) ∧ (R p i ↔ R p j)

def Circuit (R : Fin m → Fin m → Prop) (i j k : Fin m) :=
  (R i j ∧ R j k ∧ R k i) ∨ (R j i ∧ R i k ∧ R k j)

theorem Circuit.turn (h : Circuit R i j k) : Circuit R j k i :=
  h.imp (fun hh => ⟨hh.2.1,hh.2.2,hh.1⟩) (fun hh => ⟨hh.2.2,hh.1,hh.2.1⟩)

theorem Circuit.rev (h : Circuit R i j k) : Circuit R j i k := h.symm

theorem Circuit.opposed (h : Circuit R i j k) (hd : Directed W V R) (hi : i ∈ V)
    (hj : j ∈ V) (hk : k ∈ V) (hn : ¬Kin W V i j) (hm : ¬Kin W V i k) :
    ¬Identical W j k i := by
  intro he
  have ha := hd.follows _ _ _ he
  rcases h with hh|hh
  · exact (hd.total _ hi _ hk hm).mp (ha.2.mp hh.1) hh.2.2
  · exact (hd.total _ hi _ hj hn).mp (ha.2.mpr hh.2.1) hh.1

theorem Circuit.change (h : Circuit R i j k) (hd : Directed W V R)
    (he : Identical W j x i) (hf : Identical W j x k) : Circuit R i x k := by
  obtain ⟨ha,hb⟩ := hd.follows _ _ _ he
  obtain ⟨hc,hd⟩ := hd.follows _ _ _ hf
  exact h.imp (fun hh => ⟨hb.mp hh.1,hc.mp hh.2.1,hh.2.2⟩)
    (fun hh => ⟨ha.mp hh.1,hh.2.1,hd.mp hh.2.2⟩)

def Flank (W : Cells m K) (V : Set (Fin m)) (u : Bool)
    (R : Fin m → Fin m → Prop) (k i j : Fin m) :=
  Outer W V u i j ∧ Outer W V u j k ∧ Outer W V u k i ∧ Circuit R i j k

theorem Directed.flank (h : Directed W V R) (hb : BothColors W V) (hk : k ∈ V) :
    Propagates W V u (Flank W V u R k) where
  edge := fun _ _ _ _ e => e.1
  rev := fun _ _ _ _ e => ⟨e.1.rev,e.2.2.1.rev,e.2.1.rev,e.2.2.2.rev⟩
  push := by
    intro i hi j hj x hx hf hg hn
    obtain ⟨hij,hjk,hki,hc⟩ := hf
    have he := hij.identical hb hi hj hx hg hn
    have hxk : Outer W V u x k := by
      by_contra hh
      have he' := hg.identical hb hi hx hk hki.rev hh
      exact hc.opposed h hi hj hk hij.2 hki.rev.2 (he.trans he')
    have he' := hjk.rev.identical hb hk hj hx hxk.rev hn
    exact ⟨hg,hxk,hki,hc.change h he he'⟩

theorem Directed.noCircuit (h : Directed W V R) (hb : BothColors W V)
    (hi : i ∈ V) (hj : j ∈ V) (hk : k ∈ V)
    (hn : ¬Kin W V i j) (hm : ¬Kin W V j k) (hl : ¬Kin W V k i) :
    ¬Circuit R i j k := by
  intro hc
  have hv : ∃ u, Outer W V u i j := by
    by_cases he : Color W true i j
    · exact ⟨true,he,hn⟩
    · exact ⟨false,hb.cross hi hj hn he,hn⟩
  obtain ⟨u,hu⟩ := hv
  have h₁ : Outer W V u j k := by
    by_contra hh
    have hg : Outer W V (!u) j k := ⟨hb.cross hj hk hm (u := u) (fun he => hh ⟨he,hm⟩),hm⟩
    have hx : Outer W V u i k := by
      by_contra ha
      have hz : Outer W V (!u) k i :=
        ⟨hb.cross hk hi hl (u := u) (fun he => ha ⟨he.rev,fun g => hl g.symm⟩),hl⟩
      exact hc.turn.turn.opposed h hk hi hj hz.2 hg.rev.2
        (hz.identical hb hk hi hj hg.rev (fun g => hu.1.excludes (hb.proper _ hi _ hj) g.1))
    exact hc.opposed h hi hj hk hn hx.2 (hu.identical hb hi hj hk hx hh)
  have h₂ : Outer W V u k i := by
    by_contra hh
    exact hc.turn.opposed h hj hk hi hm hu.rev.2 (h₁.identical hb hj hk hi hu.rev hh)
  have he := (h.flank (u := u) hb hk).all hb hi hj ⟨hu,h₁,h₂,hc⟩ hj hk h₁
  exact he.2.1.2 (kin_refl W hb.size hk)

end Rank2.Internal.Star
