import Rank2.Forest.Allowance

/-! Heights of translated endpoints and of all nested moves are
polynomial in the initial bounds, even for a logarithmic-depth tree. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Circuit
open Polynomial Secant Micro

theorem pmax {α : Type} {L f g : α → ℕ} (hf : Poly L f) (hg : Poly L g) :
    Poly L (fun i => max (f i) (g i)) :=
  (hf.add hg).mono fun _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..)

theorem pceiling {α : Type} {L m h u : α → ℕ} (hm : Poly L m) (hh : Poly L h)
    (hu : Poly L u) :
    Poly L (fun i => ceilingH (m i) (h i) (u i)) := by
  have hd := (hu.add hh).add (Poly.const L 3)
  have hn := ((Poly.const L 2).add (hm.times hh hd)).add (Poly.const L 3)
  have ht := hm.times hd (hm.inverse hn)
  exact hu.add ((hh.add (hm.times (hm.times hh ht) hh)).add (Poly.const L 3))

theorem pface {α : Type} {L h : α → ℕ} (hh : Poly L h) :
    Poly L (fun i => facingH (h i)) := by
  have ht := pmax hh ((Poly.const L (Internal.cap Micro.evaluate)).mul (hh.add (Poly.const L 1)))
  have hr := (((Poly.const L 21).mul hh).add ((Poly.const L 16).mul ht)).add (Poly.const L 113)
  exact pmax ht (((Poly.const L 648).mul (hr.add (Poly.const L 7))).add (Poly.const L 2))

namespace Allowance
variable {m d : ℕ} {K J T : Type} [Field K] [DecidableEq K] [Fintype J]
    {g : Gauge K} {p : Palette m J T K} {x : Fin m → K}
    {a : Allowance} {P Q : ℕ[X]} {A : Wire}

def envelope (a : Allowance) := a.M + a.U + a.size + a.fuel + a.input + a.small + a.alpha

theorem peak_poly (P Q : ℕ[X]) : Poly envelope (fun a => peak a P Q) := by
  have hm : Poly envelope M := Poly.basic fun _ => by unfold envelope; omega
  have hu : Poly envelope U := Poly.basic fun _ => by unfold envelope; omega
  have hs : Poly envelope size := Poly.basic fun _ => by unfold envelope; omega
  have hf : Poly envelope fuel := Poly.basic fun _ => by unfold envelope; omega
  have hh : Poly envelope input := Poly.basic fun _ => by unfold envelope; omega
  have hx : Poly envelope small := Poly.basic fun _ => by unfold envelope; omega
  have hb : Poly envelope alpha := Poly.basic fun _ => by unfold envelope; omega
  have h₂ := Poly.const envelope 2
  have h₇ := Poly.const envelope 7
  have hp := (hx.add hb).add (Poly.const envelope 3)
  have he := ((pceiling hm hh hp).add hh).add h₇
  have hi := Poly.eval P (he.add hm)
  have hl := he.add (hf.mul hi)
  have hv := ((Poly.const envelope 108).mul (hl.add h₇)).add h₂
  have ht := ((Poly.const envelope 648).mul (hv.add h₇)).add h₂
  have hq := Poly.eval Q (((hb.add hv).add hs).add hu)
  exact (((hi.add hv).add hq).add (pface hl)).add ht

theorem input_le (a : Allowance) : a.input ≤ a.height := by unfold height; omega

omit [DecidableEq K] in
theorem caps (hM : Fintype.card (Palette.East m J) ≤ a.M)
    (h : Measured p x g a.input) : Ceiling p x g a.point a.height := by
  simp only [Palette.East,Fintype.card_sum] at hM
  have hb := ceiling h (M := a.M) (by omega) (by omega) a.point
  have hh : ceilingH a.M a.input a.point ≤ a.height := by unfold height; omega
  constructor
  intro q y he hy
  have hm := hb.bound _ _ he hy
  exact ⟨hm.center.mono hh,fun i j => (hm.core i j).trans hh,fun i j => (hm.right i j).trans hh⟩

theorem load {s : ℕ} {q : Desk A m J T s} {σ : Fin s ↪ Fin m} {v : A K}
    (hM : Fintype.card (Palette.East m J) ≤ a.M)
    (h : Measured p x g a.input) (hx : Stage.Bounded g a.small x)
    (hq : Open g q v p x σ a.read a.input a.input) (ε D : ℝ) (P Q : ℕ[X]) :
    Loaded g (a.budget ε D P Q) a.fuel q v p x σ := by
  refine ⟨hq.weaken ?_ a.input_le ?_,caps hM h,
    hx.mono (show a.small ≤ a.point by unfold point; omega),room ..⟩
  · rw [reads]; omega
  · rw [height_eq]; exact a.input_le

end Allowance
end Rank2.Forest.Circuit
