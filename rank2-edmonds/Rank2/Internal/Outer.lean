import Rank2.Internal.Pool

/-! Forcing chains on the exterior edges. We state the connectedness
of the implication classes as an induction principle on edge predicates. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star

variable {m : ℕ} {K : Type} [Field K] {W : Cells m K}
    {V S : Set (Fin m)} {i j k p x y z : Fin m} {u : Bool}
    {E : Fin m → Fin m → Prop}

def Outer (W : Cells m K) (V : Set (Fin m)) (u : Bool) (i j : Fin m) :=
  Color W u i j ∧ ¬ Kin W V i j

structure Propagates (W : Cells m K) (V : Set (Fin m)) (u : Bool)
    (E : Fin m → Fin m → Prop) : Prop where
  edge : ∀ i ∈ V, ∀ j ∈ V, E i j → Outer W V u i j
  rev : Mirror E V
  push : ∀ i ∈ V, ∀ j ∈ V, ∀ z ∈ V, E i j → Outer W V u i z →
    ¬Outer W V u j z → E i z

theorem Outer.rev (h : Outer W V u i j) : Outer W V u j i :=
  ⟨h.1.rev,fun e => h.2 e.symm⟩

theorem Outer.move (h : Outer W V u i j) (hb : BothColors W V) (hj : j ∈ V)
    (he : Kin W V i k) : Outer W V u k j :=
  ⟨he.other hb hj h.2 h.1,fun e => h.2 (he.trans hb e)⟩

theorem Outer.identical (h : Outer W V u i j) (hb : BothColors W V)
    (hi : i ∈ V) (hj : j ∈ V) (hk : k ∈ V) (g : Outer W V u i k)
    (hn : ¬Outer W V u j k) : Identical W j k i := by
  by_cases hh : Kin W V j k
  · exact hh.uniform hb hi h.rev.2
  have ha := hb.cross hj hk hh (u := u) (fun he => hn ⟨he,hh⟩)
  exact hb.forced hj hk hi ha (by simpa using h.1.rev) (by simpa using g.1.rev)

theorem BothColors.outer (h : BothColors W V) (u : Bool) : Spread (Outer W V u) V := by
  intro S hs hn he
  apply h.spans u _ hs hn
  intro x hx y hy hh
  by_cases ha : Kin W V x y
  · obtain ⟨z,hz,hn',hc⟩ := h.beyond (hs hx) u
    have hg : Outer W V u x z := ⟨hc,hn'⟩
    exact he _ (he _ hx _ hz hg) _ hy (hg.move h hz ha).rev
  · exact he _ hx _ hy ⟨hh,ha⟩

namespace Propagates

def rest (W : Cells m K) (V : Set (Fin m)) (u : Bool)
    (E : Fin m → Fin m → Prop) (x y : Fin m) := Outer W V u x y ∧ ¬ E x y

theorem other (h : Propagates W V u E) : Propagates W V u (rest W V u E) where
  edge := fun _ _ _ _ e => e.1
  rev := fun _ hi _ hj e => ⟨e.1.rev,fun g => e.2 (h.rev _ hj _ hi g)⟩
  push := fun _ hi _ hj _ hk e g hn =>
    ⟨g,fun f => e.2 (h.push _ hi _ hk _ hj f e.1 (fun r => hn r.rev))⟩

theorem three (h : Propagates W V u E) :
    Tricolor E (rest W V u E) (fun i j => ¬Outer W V u i j) V where
  p := h.rev
  q := h.other.rev
  r := fun _ _ _ _ hn he => hn he.rev
  pq := fun _ _ _ _ he hh => hh.2 he
  qr := fun _ _ _ _ he hh => hh he.1
  rp := fun _ hi _ hj hn he => hn (h.edge _ hi _ hj he)
  total := fun _ _ _ _ _ => by unfold rest; tauto
  triangle := fun _ hi _ hj _ hk he hh hn =>
    hh.2 (h.push _ hj _ hi _ hk (h.rev _ hi _ hj he) hh.1 (fun e => hn e.rev))

theorem pull (h : Propagates W V u E) (hs : S ⊆ V) (he : Stable E V S)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ V \ S) (hh : E x y) :
    Outer W V u x z ↔ Outer W V u y z := by
  refine ⟨fun g => ?_,fun g => ?_⟩
  · by_contra hn
    exact he.outside hx hz (h.push _ (hs hx) _ (hs hy) _ hz.1 hh g hn)
  · by_contra hn
    exact he.outside hy hz
      (h.push _ (hs hy) _ (hs hx) _ hz.1 (h.rev _ (hs hx) _ (hs hy) hh) g hn)

theorem spread (h : Propagates W V u E) (hb : BothColors W V)
    (hi : i ∈ V) (hj : j ∈ V) (hij : E i j) : Spread E V := by
  let S := group E V i
  have hs := group_sub E V i
  have he := group_stable E V i
  have hi' : i ∈ S := inside _ hi
  have hj' : j ∈ S := he i hi' j hj hij
  have near (x) (hx : x ∈ S) : ∃ y ∈ S, E x y := by
    let T := {y | y ∈ S ∧ ∃ z ∈ S, E y z}
    have ht : T ⊆ V := fun _ hh => hs hh.1
    have hn : Stable E V T := fun _ hy _ hz hh =>
      ⟨he _ hy.1 _ hz hh,_,hy.1,h.rev _ (hs hy.1) _ hz hh⟩
    exact (hx.2 T ht ⟨hi',_,hj',hij⟩ hn).2
  have far (x) (hx : x ∈ S) (z) (hz : z ∈ V \ S) : ¬ Kin W V x z := by
    intro hk
    obtain ⟨y,hy,hh⟩ := near x hx
    have hg := h.edge _ (hs hx) _ (hs hy) hh
    exact ((h.pull hs he hx hy hz hh).mpr (hg.move hb (hs hy) hk).rev).2 hk
  have ha : Same (Color W true) V S := by
    intro x hx y hy z hz hh
    let T := {w | w ∈ S ∧ Color W true w z}
    have ht : T ⊆ V := fun _ h => hs h.1
    have hv : Stable E V T := by
      intro a ha b hb' hh'
      have hk := he _ ha.1 _ hb' hh'
      have hg := h.pull hs he ha.1 hk hz hh'
      refine ⟨hk,?_⟩
      by_cases hm : Outer W V u a z
      · exact (hb.same_red (hs ha.1) hb' hz.1 hm.1 (hg.mp hm).1).mp ha.2
      have hn := hb.cross (hs ha.1) hz.1 (far _ ha.1 _ hz) (u := u)
        (fun hc => hm ⟨hc,far _ ha.1 _ hz⟩)
      have hn' := hb.cross hb' hz.1 (far _ hk _ hz) (u := u)
        (fun hc => hm (hg.mpr ⟨hc,far _ hk _ hz⟩))
      exact (hb.same_red (hs ha.1) hb' hz.1 hn hn').mp ha.2
    exact ((group_trans (group_symm h.rev hi hx) hy).2 T ht ⟨hx,hh⟩ hv).2
  have ha' : S = V := by
    by_contra hn
    exact (h.edge i hi j hj hij).2 ⟨S,⟨hs,hn,ha⟩,hi',hj'⟩
  apply group_any
  intro x hx
  have hx' : x ∈ S := ha'.symm ▸ hx
  have hh := group_symm h.rev hi hx'
  exact Set.Subset.antisymm (group_sub ..) (fun y hy => group_trans hh (show y ∈ S by rw [ha']; exact hy))

theorem all (h : Propagates W V u E) (hb : BothColors W V)
    (hi : i ∈ V) (hj : j ∈ V) (hij : E i j)
    (hx : x ∈ V) (hy : y ∈ V) (he : Outer W V u x y) : E x y := by
  by_contra hn
  apply h.three.gallai hb.size (h.spread hb hi hj hij)
    (h.other.spread hb hx hy ⟨he,hn⟩)
  apply (hb.outer (!u)).mono
  intro a ha b hb' hc hh
  exact hh.1.excludes (hb.proper _ ha _ hb') hc.1

end Propagates
end Rank2.Internal.Star
