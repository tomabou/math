import Rank2.UniformPre.Speed
import Rank2.Synth.Build
import Rank2.Static.Limit

/-! Call a solver on the smaller shape. The same mask is returned;
only the scalar rank is adjusted. Recovering a witness is a mathematical
consequence of the returned mask being inclusion-minimal. -/
set_option autoImplicit false
namespace Rank2.UniformPre
open UniformMM
open UniformDense (tick pass fill fillW fill_ok fill_same Post Same)
variable {K I J T : Type} [Field K] {g : Gauge K}
    {n p m q h w N b c r H G C d : ℕ} {D s : ℝ} {B : Config}
open Synth (Answers)
variable [DecidableEq K] {a : Data n p m K} {full : Bool}
    {f : Reduced m K → Run (ℕ × Support m)}

/-- Two calls at four steps per handoff. The remaining twelve cover
the projections, forming 2m by addition, adding the two ranks,
subtracting 2m, and constructing and returning the result. -/
def finish (B : Config) (h : K → ℕ) (a : Data n p m K)
    (f : Reduced m K → Run (ℕ × Support m)) : Run (ℕ × Support m) :=
  pass (run B h a) fun z =>
  pass (f z.2) fun y =>
    .step (z.1+y.1-(m+m),y.2) 12

theorem finish_answer (hs : Solves B C D s) (ha : Pencil.InputBound g b a)
    (hf : ∀ x : Reduced m K, Pencil.InputBound g (peak C n p m b) x →
      Answers full x (f x) w) :
    Answers full a (finish B (height g) a f) (⌊D*(extent n p m:ℝ)^s⌋₊+w+20) := by
  let z := run B (height g) a
  obtain ⟨h₀,ht,_,hx⟩ := hs n p m K g b a ha
  obtain ⟨hy,hw,hu⟩ := hf z.val.2 hx
  have h₁ : (finish B (height g) a f).val.1=Pencil.rank a (Support.all m) := by
    change z.val.1+(f z.val.2).val.1-(m+m)=_
    rw [hy,← two_mul]
    exact h₀.recover (Support.all m)
  refine ⟨h₁,?_,fun he => ?_⟩
  · change z.work+4+((f z.val.2).work+4+12) ≤ _
    have ht' : z.work ≤ ⌊D*(extent n p m:ℝ)^s⌋₊ := Nat.le_floor ht
    omega
  have hh : Pencil.First a (finish B (height g) a f).val.2 := h₀.first (hu he).2.2
  exact ⟨hh.optimal,h₁.symm ▸ hh.optimal.witness,hh⟩

theorem finish_ok (hs : Solves B C D s) (ha : Pencil.InputBound g b a)
    (hf : ∀ x : Reduced m K, Pencil.InputBound g (peak C n p m b) x →
      Answers full x (f x) w ∧ (f x).peak ≤ H) :
    Answers full a (finish B (height g) a f)
      (⌊D*(extent n p m:ℝ)^s⌋₊+w+20) ∧
    (finish B (height g) a f).peak ≤ peak C n p m b + H := by
  let z := run B (height g) a
  refine ⟨finish_answer hs ha (fun x hx => (hf x hx).1),?_⟩
  obtain ⟨_,_,hb,hx⟩ := hs n p m K g b a ha
  have hh := (hf z.val.2 hx).2
  change max z.peak (max (f z.val.2).peak 0) ≤ _
  exact max_le (hb.trans (Nat.le_add_right ..)) (by omega)

end Rank2.UniformPre
