import Rank2.Internal.PulseForward

/-! Generic single-coordinate motion, without assuming the starting frame is clean. -/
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
open Rank2.Prime (lhs rhs mid upper lower newCells at_framed at_cells at_defect
    first second linearTerm squareTerm)
variable {U : Mid m (Ext K)} {t : Fin m → K}

theorem raw_includes (hr : Ray C (pin k) U) (hf : Framed a b (Support.all m) F G) :
    Includes (clean (cells F C G)) (clean (newCells F G (lhs a C U) (mid C U) (rhs b C U))) := by
  have ha := (hr.left a).at_zero
  have hb := (hr.right b).at_zero
  have hc := hr.center.at_zero
  constructor
  · intro i j hij
    unfold Edge H at *
    rw [Rank2.Prime.clean_H] at hij ⊢
    exact (at_cells hf ha hc hb rfl rfl 1 0).nonzero hij
  · intro i j hn
    have hn' : defect (cells F C G) i j ≠ 0 := by simpa [gap,P,R,defect] using hn
    have hh := (at_defect hf ha hc hb rfl rfl).nonzero hn'
    simpa [gap,P,R,defect] using hh

theorem raw_same (hr : Ray C (pin k) U) (hf : Framed a b (Support.all m) F G)
    (hv : Vanishes a C b (Support.all m) t)
    (hp : Naji.Prime (Edge (clean (cells F C G))))
    (hn : ¬Rank2.Prime.Balanced (clean (cells F C G))) :
    Edge (clean (newCells F G (lhs a C U) (mid C U) (rhs b C U))) =
      Edge (clean (cells F C G)) := by
  have hw := silent hf hv
  have hf' := sample_framed hr hf hv
  have hz := silent hf' (sample_zero hr hv)
  have hg := (pair (hf.map (inc K)) (sample_ray hr) hf'
    (silent (hf.map (inc K)) (lift_vanishes _ hv)).standard hz.standard).2
  have he : clean (cells (mapFrames (inc K) F) (C.map (inc K)) (mapFrames (inc K) G)) =
      lift (inc K) (clean (cells F C G)) := by
    rw [lift_cells]
    funext i j
    ext u v
    fin_cases u <;> fin_cases v <;> simp [lift,delta]
  rw [he] at hg
  have hp' := hp
  rw [←lift_edge (inc K)] at hp'
  have hh := classify hw hp hn
  have hh' := (forward hp' (lift_standard _ hw.standard) hz hg
    ((of_lift _ _).trans (raw_includes hr hf)) (by rw [lift_full,lift_half]; exact hh)).1
  exact hh'.trans (lift_edge _ _)

theorem raw_zero (hr : Ray C (pin k) U) (hf : Framed a b (Support.all m) F G)
    (hv : Vanishes a C b (Support.all m) t)
    (hp : Naji.Prime (Edge (clean (cells F C G))))
    (hn : ¬Rank2.Prime.Balanced (clean (cells F C G)))
    (he : H (clean (cells F C G)) i j = 0) :
    Internal.hit (lhs a C U) (mid C U) (rhs b C U) i j = 0 := by
  rw [(sample_framed hr hf hv).hit _ rfl rfl]
  by_contra e
  have hh : Edge (clean (newCells F G (lhs a C U) (mid C U) (rhs b C U))) i j := by
    rw [Edge,H,Rank2.Prime.clean_H]; exact e
  rw [raw_same hr hf hv hp hn] at hh
  exact hh he

theorem raw_terms (hf : Framed a b (Support.all m) F G)
    (hv : Vanishes a C b (Support.all m) t)
    (hp : Naji.Prime (Edge (clean (cells F C G))))
    (hn : ¬Rank2.Prime.Balanced (clean (cells F C G)))
    (he : H (clean (cells F C G)) i j = 0) (k) :
    linearTerm a C b i j (pin k) () () = 0 ∧ squareTerm a C b i j (pin k) (pin k) () () = 0 := by
  obtain ⟨U,hr⟩ := Rank2.Prime.ray C (pin k)
  exact ((hr.hit a b i j).vanishing (raw_zero hr hf hv hp hn he)).2

theorem twice (hr : Ray C (pin k) U) (hf : Framed a b (Support.all m) F G)
    (hv : Vanishes a C b (Support.all m) t)
    (hp : Naji.Prime (Edge (clean (cells F C G))))
    (hn : ¬Rank2.Prime.Balanced (clean (cells F C G)))
    (he : H (clean (cells F C G)) i j = 0) (l) :
    linearTerm (lhs a C U) (mid C U) (rhs b C U) i j (pin l) () () = 0 := by
  have hh := raw_same hr hf hv hp hn
  have hp' := hh.symm ▸ hp
  have he' : H (clean (newCells F G (lhs a C U) (mid C U) (rhs b C U))) i j = 0 := by
    by_contra h
    change Edge (clean (newCells F G (lhs a C U) (mid C U) (rhs b C U))) i j at h
    rw [hh] at h; exact h he
  exact (raw_terms (sample_framed hr hf hv) (sample_zero hr hv) hp'
    ((raw_includes hr hf).active hn) he' l).1

end Rank2.Internal.Pulse
