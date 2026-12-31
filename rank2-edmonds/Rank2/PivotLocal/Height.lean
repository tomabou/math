import Rank2.PivotLocal.Schedule

/-! A single polynomial with natural coefficients controls both the largest intermediate height and the additive output growth. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.PivotLocal
open Large Matrix Finset Module Run Code Scheme Transfer Pencil Polynomial

variable {d n p m s f w H H' G b h k a t : ℕ}
  {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {v₀ : Data n p m K}
  {z : Fin d → K} {x y x' : Fin m → K} {D D' : Scene n p m K}
  {P : ℕ[X]} {c : Rig s f w H G H'} {q : Local.Improve.Step d n p m}
  {S : Support m} {N : ℕ}
  {δ ε : ℝ} {C Q r i j l B : ℕ} {D₀ : ℝ}

def total (B C G : ℕ) (P : ℕ[X]) (d m r b h : ℕ) :=
  allowance (length B r) b +
    heightLimit (r^401) (r^402) (G*(4*r^401)) (length B r) (price G C P d m r) b h

namespace Heights
open Tame

variable {α : Type} {L b h d m r : α → ℕ}

theorem charge (G C i j : ℕ) (P : ℕ[X]) (hd : Poly L d) (hm : Poly L m)
    (hr : Poly L r) (hb : Poly L b) :
    Poly L (fun u => tax G C P i j (d u) (m u) (r u) (b u)) := by
  have hs := power hr j
  have hf := power hr (j+1)
  have hn := hs.mul hs
  have hH := (Poly.const L C).mul hn
  have hG := (Poly.const L G).mul ((Poly.const L 4).mul hf)
  have he := extent_poly hn hb
  have hp := stages hn hH hG he 2
  have hq := stages hf (power hr (j+2)) hG he 2
  have hx := stages hn hH hG he 66
  have hu := Poly.eval P (((he.add hd).add hm).add (power hr i))
  exact hu.add (hb.add ((hp.add hq).add hx))

theorem passes (B : ℕ) (hr : Poly L r) (hb : Poly L b) :
    Poly L (fun u => allowance (length B (r u)) (b u)) := by
  have hi := ((Poly.const L B).mul (power hr 398)).add (Poly.const L 1)
  have hj := ((Poly.const L 100).mul (power hr 312)).add (Poly.const L 1)
  have hk := ((Poly.const L 100).mul (power hr 294)).add (Poly.const L 1)
  have hb' := hb.add (Poly.const L 2)
  exact hb'.add (((hi.add hj).add hk).mul (hb'.add (Poly.const L 3)))

theorem all (B C G : ℕ) (P : ℕ[X]) (hd : Poly L d) (hm : Poly L m)
    (hr : Poly L r) (hb : Poly L b) (hh : Poly L h) :
    Poly L (fun u => total B C G P (d u) (m u) (r u) (b u) (h u)) := by
  have hu := passes B hr hb
  have hn := power hr 401
  have hG := (Poly.const L G).mul ((Poly.const L 4).mul hn)
  have hi := stages hn (power hr 402) hG (hh.add (hb.add (Poly.const L 2))) 12
  have h₁ := charge G C 44 200 P hd hm hr (hh.add hu)
  have h₂ := charge G C 53 213 P hd hm hr (hh.add hu)
  have h₃ := charge G C 56 225 P hd hm hr (hh.add hu)
  exact hu.add (((Poly.const L 2).add hi).add ((h₁.add h₂).add h₃))

theorem uniform (B C G Q : ℕ) (P : ℕ[X]) :
    ∃ Z : ℕ[X], ∀ b d m h, total B C G P d m (Scale.radius Q m) b h ≤ Z.eval (b+d+m+h) := by
  let L : ℕ × ℕ × ℕ × ℕ → ℕ := fun u => u.1+u.2.1+u.2.2.1+u.2.2.2
  have hb : Poly L Prod.fst := Poly.basic (by intro u; dsimp [L]; omega)
  have hd : Poly L (fun u => u.2.1) := Poly.basic (by intro u; dsimp [L]; omega)
  have hm : Poly L (fun u => u.2.2.1) := Poly.basic (by intro u; dsimp [L]; omega)
  have hh : Poly L (fun u => u.2.2.2) := Poly.basic (by intro u; dsimp [L]; omega)
  have hr : Poly L (fun u => Scale.radius Q u.2.2.1) :=
    ((Poly.const L Q).add ((Poly.const L 2).mul ((Poly.const L 1).add hm))).mono
      (fun u => Scale.integer Q _)
  obtain ⟨Z,hZ⟩ := all B C G P hd hm hr hb hh
  exact ⟨Z,fun b d m h => hZ (b,d,m,h)⟩

end Heights
end Rank2.PivotLocal
