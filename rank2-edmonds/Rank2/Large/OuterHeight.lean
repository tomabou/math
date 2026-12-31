import Rank2.Large.Fuel

/-! Uniform polynomial peak for a whole outer round. It bounds every
iteration because a changed coordinate is taken from the original grid. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.Large.Batch.Height
open Polynomial Tame

variable {α : Type} {L n b d r m q H G : α → ℕ}

theorem paint (hq : Poly L q) (hb : Poly L b) :
    Poly L (fun a => Paint.peak (q a) (b a)) := by
  have hn := power hq 403
  have hH := power hq 404
  have hv := hn.times (hn.inverse (hb.add (Poly.const L 2))) hb
  have hs := ((Poly.const L 2).mul hv).add (Poly.const L 7)
  have hf := (hs.add (hn.product hH hs hs)).add (Poly.const L 3)
  exact (((Tame.read hn hs).add hf).add hs).add (Poly.const L 4)

theorem project (hn : Poly L n) (hH : Poly L H) (hG : Poly L G) (hb : Poly L b) :
    Poly L (fun a => Projector.peak (n a) (H a) (G a) (b a)) := by
  have hv := (((Poly.const L 4).mul hn).gauss hb hG).add (hn.inverse hb)
  have hi := hn.product hH hv hb
  exact (hb.add (hn.product hH hb hi)).add (Poly.const L 3)

theorem assemble (hq : Poly L q) (hG : Poly L G) (hb : Poly L b) :
    Poly L (fun a => Assemble.peak (q a) (G a) (b a)) := by
  have hn := power hq 403
  have hp := project hn (power hq 404) (hG.mul ((Poly.const L 4).mul hn)) hb
  exact (paint hq hb).add (hp.add (paint hq hp))

theorem meeting (Z : ℕ[X]) (hm : Poly L m) (hr : Poly L r)
    (hn : Poly L n) (hH : Poly L H) (hG : Poly L G) (hb : Poly L b) :
    Poly L (fun a => Meeting.peak (m a) (r a) (n a) (H a) (G a) (b a) Z) := by
  have hc := stages hn hH hG hb 43
  have h := (hc.add hc).add (Poly.const L 3)
  exact h.add (Poly.eval Z (((hb.add h).add hm).add (power hr 33)))

theorem trial (C : ℕ) (R Z : ℕ[X]) (hd : Poly L d) (hm : Poly L m)
    (hr : Poly L r) (hb : Poly L b) :
    Poly L (fun a => fineHeight C R Z (r a) (d a) (m a) (b a)) := by
  obtain ⟨P,hP⟩ := Tame.trial C R Z
  exact (Poly.eval P (((hb.add hd).add hm).add hr)).mono fun _ => hP .. 

theorem total (C : ℕ) (R Z : ℕ[X]) (hd : Poly L d) (hm : Poly L m)
    (hr : Poly L r) (hb : Poly L b) :
    Poly L (fun a => Round.peak C R Z (d a) (m a) (r a) (b a)) := by
  have hn := power hr 3201
  have hH := power hr 3202
  have hG := (Poly.const L C).mul ((Poly.const L 4).mul hn)
  have h₁ := stages hn hH hG hb 12
  have h₂ := stages hn hH hG h₁ 8
  have h₃ := (trial C R Z hd hm hr h₂).add (meeting Z hm hr hn hH hG h₂)
  exact h₁.add ((assemble (power hr 8) (Poly.const L C) h₁).add (h₂.add h₃))

theorem uniform (C : ℕ) (R Z : ℕ[X]) :
    ∃ P : ℕ[X], ∀ d m r b, Round.peak C R Z d m r b ≤ P.eval (b+d+m+r) := by
  let M : ℕ × ℕ × ℕ × ℕ → ℕ := fun u => u.2.2.2+u.1+u.2.1+u.2.2.1
  have hd : Poly M Prod.fst := Poly.basic (by intro u; dsimp [M]; omega)
  have hm : Poly M (fun u => u.2.1) := Poly.basic (by intro u; dsimp [M]; omega)
  have hr : Poly M (fun u => u.2.2.1) := Poly.basic (by intro u; dsimp [M]; omega)
  have hb : Poly M (fun u => u.2.2.2) := Poly.basic (by intro u; dsimp [M]; omega)
  obtain ⟨P,hP⟩ := total C R Z hd hm hr hb
  exact ⟨P,fun d m r b => hP (d,m,r,b)⟩

end Rank2.Large.Batch.Height
