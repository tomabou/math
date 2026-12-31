import Rank2.Internal.PulseTriangle

/-! Reverse specialization for a full prime graph. A strict degeneration
with a universal moving site can only produce the star at that site. -/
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

theorem Model.edge (hm : Model W Z k s u) (h : value W k s i j ≠ 0) :
    Edge Z i j := by
  rw [Edge,hit hm]; exact mul_ne_zero hm.nz h

theorem Model.center (hm : Model W Z k s u) (hw : Standard W) (e : Edge W i k) :
    Edge Z i k :=
  hm.edge (by rw [Pulse.center hw e]; exact mul_ne_zero (pow_ne_zero _ (hm.live hw)) e)

theorem Model.outer (hm : Model W Z k s u) (hw : Standard W)
    (h : H W i k = 0) (h' : H W j k = 0) (e : Edge W i j) :
    Edge Z i j :=
  hm.edge (by
    rw [Pulse.outer hw h h']
    exact mul_ne_zero (mul_ne_zero (hm.nonzeroA (hw.noEdge h)) (hm.nonzeroB h')) e)

theorem Model.product (hm : Model W Z k s u) (hw : Standard W) (h : H W k l = 0)
    (e : value W k s i j = A W k s l * B W k s l * H W i j)
    (g : Edge W i j) : Edge Z i j :=
  hm.edge (by
    rw [e]
    exact mul_ne_zero (mul_ne_zero (hm.nonzeroA h) (hm.nonzeroB (hw.noEdge h))) g)

theorem Model.border (hm : Model W Z k s u) (hw : Standard W)
    (e : Edge W i k) (h : H W j k = 0) (g : Edge W i j)
    (hf : Rank2.Prime.first W k j i = 0) : Edge Z i j :=
  hm.product hw (hw.noEdge h) (by rw [Pulse.border hw e h,hf,mul_zero,add_zero]; ring) g

theorem Model.triangle (hm : Model W Z k s u) (hw : Silent W (Support.all m))
    (hf : Full W) (hp : Naji.Prime (Edge W)) (hn : ¬ Cut.Whole W k)
    (e : Edge W i k) (f : Edge W j k) (g : Edge W i j) : Edge Z i j := by
  obtain ⟨l,hl,hh⟩ := Pulse.triangle hw hf hp hn e f g
  exact hm.product hw.standard hl.2 (hh.value hw.standard e f s) g

theorem Model.whole (hm : Model W Z k s u) (hw : Standard W) (h : Cut.Whole W k) :
    Cut.Whole Z k := fun i hi => hm.center hw (h i hi)

theorem Model.universal (hm : Model W Z k s u) (hw : Silent W (Support.all m))
    (hf : Full W) (hp : Naji.Prime (Edge W)) (h : Cut.Whole W k)
    (h' : Naji.Prime (Edge Z)) (hs : Includes Z W) (e : Edge W i k)
    (f : Edge W j k) (g : Edge W i j) : Edge Z i j := by
  obtain ⟨q,_,hq,a⟩ := h'.other i k (hp.ne e)
  have hu := scaled hw hf hp e f g e (h q hq) (hs.edge a) s
  apply hm.edge
  intro hz
  rw [hz,zero_mul] at hu
  have hh : value W k s i q ≠ 0 := by
    intro hq'
    exact a (by rw [hit hm,hq',mul_zero])
  exact mul_ne_zero hh g hu.symm

theorem active_border (hm : Model W Z k s u) (hw : Silent W (Support.all m))
    (hf : Full W) (e : Edge W i k) (h : H W j k = 0) (g : Edge W i j) :
    Edge Z i j := by
  by_cases he : j = k
  · subst j; exact hm.center hw.standard e
  exact hm.border hw.standard e h g (hw.first_zero rfl rfl rfl
    (locked hw.standard hf ⟨Ne.symm he,hw.standard.noEdge h⟩))

theorem full_reverse (ht : Turn W Z k) (hw : Silent W (Support.all m)) (hz : Standard Z)
    (hf : Full W) (hp : Naji.Prime (Edge W)) (hs : Includes Z W)
    (h : Cut.NoCenter Z ∨ Naji.Prime (Edge Z)) : Edge Z = Edge W := by
  obtain ⟨s,u,hm⟩ := ht
  ext i j
  refine ⟨fun g => hs.edge g,?_⟩
  intro g
  by_cases e : H W i k = 0
  · by_cases f : H W j k = 0
    · exact hm.outer hw.standard e f g
    exact hz.back (active_border hm hw hf f e (hp.symm g))
  by_cases f : H W j k = 0
  · exact active_border hm hw hf e f g
  by_cases hn : Cut.Whole W k
  · exact hm.universal hw hf hp hn (h.resolve_left (fun x => x k (hm.whole hw.standard hn))) hs e f g
  exact hm.triangle hw hf hp hn e f g

end Rank2.Internal.Pulse
