import Rank2.Internal.PulseMixed

/-! In a marked prime silent cell table no coordinate can gain edges
under generic motion, and specialization cannot remove an edge unless
the resulting graph has a universal vertex. -/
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

theorem half_reverse (hw : Rigid W) (hf : Half W)
    (ht : Turn W Z k) (hz : Standard Z) (hs : Includes Z W) : Edge Z = Edge W := by
  obtain ⟨s,u,hm⟩ := ht
  ext i j
  refine ⟨fun g => hs.edge g,?_⟩
  intro g
  by_cases e : H W i k = 0
  · by_cases f : H W j k = 0
    · exact hm.outer hw.standard e f g
    exact hz.back (hm.border hw.standard f e (hw.standard.back g)
      (hw.first_zero (hw.standard.noEdge e) j))
  by_cases f : H W j k = 0
  · exact hm.border hw.standard e f g (hw.first_zero (hw.standard.noEdge f) i)
  exact (g (independent hf e f)).elim

theorem reverse (hw : Rigid W) (ht : Turn W Z k) (hz : Standard Z)
    (hs : Includes Z W) (h : Cut.NoCenter Z ∨ Naji.Prime (Edge Z)) : Edge Z = Edge W := by
  rcases hw.kind with hf|hf
  · exact full_reverse ht hw.silent hz hf hw.prime hs h
  exact half_reverse hw hf ht hz hs

theorem Rigid.back (hw : Rigid W) (ht : Turn W Z k) (hz : Silent Z (Support.all m))
    (hs : Includes Z W) (hn : ¬Rank2.Prime.Balanced Z) (h : Cut.NoCenter Z) :
    Rigid Z ∧ Edge Z = Edge W ∧ Includes W Z := by
  have he := reverse hw ht hz.standard hs (.inl h)
  have hp : Naji.Prime (Edge Z) := by rw [he]; exact hw.prime
  exact ⟨⟨hz,hp,hn⟩,he,(forward hp hz.standard hw.silent ht hs (classify hz hp hn)).2⟩

theorem Rigid.drop (hw : Rigid D) (he : Edge W = Edge D)
    (hz : Silent W (Support.all m)) (hn : ¬Rank2.Prime.Balanced W) : Rigid W :=
  ⟨hz,by rw [he]; exact hw.prime,hn⟩

theorem lift_rigid (g : K →+* L) (hw : Rigid (lift g W)) (hs : Silent W (Support.all m)) :
    Rigid W :=
  hw.drop (lift_edge _ _).symm hs ((of_lift _ _).active hw.marked)

theorem lift_noCenter (g : K →+* L) (h : Cut.NoCenter W) : Cut.NoCenter (lift g W) := by
  intro k e
  exact h k (fun i hi => (of_lift g W).edge (e i hi))

theorem back_sample {Z : Cells m (Ext K)} (hs : Sample W Z k)
    (hz : Rigid Z) (hw : Silent W (Support.all m))
    (hn : ¬Rank2.Prime.Balanced W) (h : Cut.NoCenter W) :
    Rigid W ∧ Edge W = Edge Z ∧ Includes Z W := by
  obtain ⟨hh,he,hi⟩ := hz.back hs.reverse (lift_silent _ hw)
    ((of_lift _ _).trans hs.keeps) ((to_lift _ _).active hn) (lift_noCenter _ h)
  exact ⟨lift_rigid _ hh hw,(lift_edge _ _).symm.trans he,hi.trans (of_lift _ _)⟩

end Rank2.Internal.Pulse
