import Rank2.Internal.PulseBipartite

/-! Rigidity under an edge- and defect-preserving one-coordinate move.
This proves the absence of exposed nonedges on the inactive side of the bipartition. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Pulse
open Cut (src snk line column Row Col)
open Rank2.Prime (P Q H R Edge Far gap Standard clean feedback Silent Locked)
open Transfer Pencil Bridge
open scoped Matrix
variable {m : ℕ} {K : Type} [Field K] {W Z : Cells m K} {i j k l : Fin m}
    {s u x y : K} {F G F' G' : Frames m K} {f : Fin m → Row K}
    {a : Left m K} {b : Right m K} {C S : Mid m K} {M D E T : Mat2 K}
open Rank2.Prime (Full Half Balanced Positive Ray Ext inc ind point AM At Taylor)
variable {L : Type} [Field L] {D : Cells m L} {g : K →+* L}
variable {r : Fin m → K} {v : K}

theorem same_side (hs : Half W) (e : Edge W i k) (f : Edge W j k) :
    Positive W i ↔ Positive W j := (hs.separated e).trans (hs.separated f).symm

theorem independent (hs : Half W) (e : Edge W i k) (f : Edge W j k) :
    H W i j = 0 := by
  by_contra h
  have hh := hs.separated h
  have hi := same_side hs e f
  tauto

theorem no_growth (hp : Naji.Prime (Edge W)) (hs : Half W) (hw : Standard W)
    (hz : Silent Z (Support.all m)) (ht : Turn Z W k) (he : Edge Z = Edge W)
    (hf : Full Z) : False := by
  obtain ⟨s,u,hm⟩ := ht
  obtain ⟨j,e⟩ := hp.has k
  by_cases hk : Positive W k
  · obtain ⟨i,_,hij,f⟩ := hp.other k j (hp.ne e)
    have hn : Far W j i := ⟨hij.symm,independent hs (hp.symm e) (hp.symm f)⟩
    have hn' : Far Z j i := by rw [far_eq he]; exact hn
    have h₁ : Edge Z j k := by rw [he]; exact hp.symm e
    have h₂ : Edge Z i k := by rw [he]; exact hp.symm f
    have he' := hm.near hz h₁ h₂ (locked hz.standard hf hn')
    rw [clean_eq hw] at he'
    exact (hs.separated e).mp hk ⟨i,by rw [he']; exact hf hn'⟩
  obtain ⟨i,_,hik,f⟩ := hp.other j k (hp.ne e).symm
  have hn : Far W i k := ⟨hik,independent hs (hp.symm f) e⟩
  have hn' : Far Z i k := by rw [far_eq he]; exact hn
  have he' := hm.incoming hz.standard hn'.2
  rw [clean_eq hw] at he'
  exact hk ((same_side hs (hp.symm f) e).mp ⟨k,by rw [he']; exact hf hn'⟩)

theorem forward_half (hp : Naji.Prime (Edge W)) (hs : Half W) (hw : Standard W)
    (hz : Silent Z (Support.all m)) (ht : Turn Z W k) (hi : Includes W Z) :
    Half Z := by
  have hn : ¬Rank2.Prime.Balanced W := by
    obtain ⟨i,j,hj⟩ := half_positive hp hs
    exact fun h => hj (h i j)
  have hp' := hi.prime hs hw hz.standard hp
  rcases classify hz hp' (hi.active hn) with hf|hf
  · have he := full_reverse ht hz hw hf hp' hi (.inr hp)
    exact (no_growth hp hs hw hz ht he.symm hf).elim
  exact hf

theorem forward (hp : Naji.Prime (Edge W)) (hw : Standard W)
    (hz : Silent Z (Support.all m)) (ht : Turn Z W k) (hi : Includes W Z)
    (ha : Full W ∨ Half W) :
    Edge Z = Edge W ∧ Includes Z W := by
  rcases ha with hf|hs
  · obtain ⟨he,hf'⟩ := hi.full hz.standard hf
    refine ⟨he,?_,fun i j h => hf (by rw [←far_eq he]; exact hz.standard.far h)⟩
    rw [he]; exact fun _ _ h => h
  have hs' := forward_half hp hs hw hz ht hi
  have he := hi.same hp hs hs' hw hz.standard
  refine ⟨he,?_,?_⟩
  · rw [he]; exact fun _ _ h => h
  intro i j h
  apply hs.on (by rw [←far_eq he]; exact hz.standard.far h)
  rw [hi.colors hp hs hs']
  exact ⟨j,h⟩

theorem sample_eq (hw : Silent W (Support.all m)) (hp : Naji.Prime (Edge W))
    (ha : Full W ∨ Half W) {Z : Cells m (Ext K)} (hs : Sample W Z k) :
    Edge Z = Edge W ∧ Includes Z W := by
  have hp' : Naji.Prime (Edge (lift (inc K) W)) := by rw [lift_edge]; exact hp
  obtain ⟨he,he'⟩ := forward hp' (lift_standard _ hw.standard) hs.silent hs.reverse
    ((of_lift _ _).trans hs.keeps)
    (by rw [lift_full,lift_half]; exact ha)
  exact ⟨he.trans (lift_edge _ _),he'.trans (of_lift _ _)⟩

end Rank2.Internal.Pulse
