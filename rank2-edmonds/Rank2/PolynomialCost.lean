import Rank2.GridSolver
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Explicit polynomial domination. Parameters that count arithmetic
operations do not enter the height of a completed trial. -/
set_option autoImplicit false
noncomputable section
namespace Rank2
open Polynomial Elim

def Poly {α : Type} (L f : α → ℕ) : Prop :=
  ∃ P : ℕ[X], ∀ a, f a ≤ P.eval (L a)

namespace Poly
variable {α : Type} {L n p m b c h w t : α → ℕ}

theorem basic (h : ∀ a, n a ≤ L a) : Poly L n :=
  ⟨X,fun a => by simpa using h a⟩

theorem const (L : α → ℕ) (k : ℕ) : Poly L (fun _ => k) :=
  ⟨C k,fun a => by simp⟩

theorem add (hn : Poly L n) (hb : Poly L b) : Poly L (fun a => n a + b a) := by
  obtain ⟨P,hP⟩ := hn
  obtain ⟨Q,hQ⟩ := hb
  exact ⟨P+Q,fun a => by rw [eval_add]; exact Nat.add_le_add (hP a) (hQ a)⟩

theorem mul (hn : Poly L n) (hb : Poly L b) : Poly L (fun a => n a * b a) := by
  obtain ⟨P,hP⟩ := hn
  obtain ⟨Q,hQ⟩ := hb
  exact ⟨P*Q,fun a => by rw [eval_mul]; exact Nat.mul_le_mul (hP a) (hQ a)⟩

theorem mono (hb : Poly L b) (h : ∀ a, c a ≤ b a) : Poly L c := by
  obtain ⟨P,hP⟩ := hb
  exact ⟨P,fun a => (h a).trans (hP a)⟩

theorem volume (hn : Poly L n) (hb : Poly L b) :
    Poly L (fun a => vol (n a) (b a)) := hb.mul (hn.mul hn)

theorem times (hn : Poly L n) (hb : Poly L b) (hc : Poly L c) :
    Poly L (fun a => multH (n a) (b a) (c a)) :=
  (((hn.volume hb).add (hn.volume hc)).add hn).add (const _ _)

theorem det (hn : Poly L n) (hb : Poly L b) :
    Poly L (fun a => detH (n a) (b a)) := (hb.mul hn).add (hn.mul hn)

theorem inverse (hn : Poly L n) (hb : Poly L b) :
    Poly L (fun a => invH (n a) (b a)) := by
  have hd := hn.det (hn.volume hb)
  exact (hd.add hd).add (const _ 2)

theorem schur (hn : Poly L n) (hb : Poly L b) :
    Poly L (fun a => schurH (n a) (b a)) :=
  (hb.add (hn.times (hn.times hb (hn.inverse hb)) hb)).add (const _ _)

theorem product (hn : Poly L n) (hh : Poly L h) (hb : Poly L b) (hc : Poly L c) :
    Poly L (fun a => prodH (n a) (h a) (b a) (c a)) :=
  ((((hb.add hc).add (hn.volume hb)).add (hn.volume hc)).add hh).add (const _ _)

theorem peak (hn : Poly L n) (hb : Poly L b) (hh : Poly L h) :
    Poly L (fun a => peakBound (n a) (b a) (h a)) := by
  have hu := hn.schur hb
  have hv := hn.inverse hu
  have hz := hn.product hh hu hv
  have hs := (hu.add (hn.product hh hz hu)).add (const _ 3)
  have hl := (hv.add (hn.product hh hv hz)).add (const _ 3)
  have hm := ((hv.add (hn.product hh hl hz)).add (const _ 3)).add hl
  exact ((hs.add hm).add hu).add (const _ 4)

theorem gauss (hn : Poly L n) (hb : Poly L b) (hh : Poly L h) :
    Poly L (fun a => limit (n a) (b a) (h a)) :=
  ((hn.volume hb).add (const _ 2)).add (hn.peak (hb.add (const _ 2)) hh)

theorem solve (hn : Poly L n) (hh : Poly L h) (hb : Poly L b) :
    Poly L (fun a => solveH (n a) (h a) (b a)) :=
  (hb.add (((const _ 4).mul hn).gauss hb hh)).add (hn.inverse hb)

theorem prepare (hn : Poly L n) (hh : Poly L h) (hc : Poly L c) (hb : Poly L b) :
    Poly L (fun a => Compress.prepareH (n a) (h a) (c a) (b a)) := by
  have hp := hn.solve hc hb
  have hZ := hn.product hh hb (hn.product hh hp hb)
  have hL := (hb.add hZ).add (const _ 3)
  have hR := (hb.add (hn.product hh (hn.product hh hb hp) hb)).add (const _ 3)
  have hD := hn.product hh (hn.solve hc hL) hL
  have hE := hn.product hh hR (hn.solve hc hR)
  exact ((hp.add hD).add hE).add hZ

theorem grid (C G G' : ℕ) (hn : Poly L n) (hp : Poly L p) (hm : Poly L m) (hb : Poly L b) :
    Poly L (fun a => Grid.gridBits C G G' (n a) (p a) (m a) (b a)) := by
  have ht := (const _ 2).mul ((((const _ 1).add hn).add hp).add hm)
  have hk := (const _ 4).mul ((const _ 1).add hm)
  have h₀ := ht.prepare ((const _ C).mul ht) ((const _ G).mul ((const _ 4).mul ht)) hb
  exact h₀.add (hk.solve ((const _ G').mul ((const _ 4).mul hk)) (h₀.add (const _ 7)))

end Poly
end Rank2
