import Rank2.Assembly.Execute

/-! Polynomial envelopes for one call and for a bounded sequence of
calls. Only the additive height increment is iterated. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Assembly
open Matrix Run Pencil Compress

variable {K L : Type} [Field K] [Field L] {n p m d w v i j k b h C G : ℕ}
    {a : Data n p m K} {B : Basic m K} {s : Support m} {g : Gauge K}
open Polynomial

theorem pass_poly {α : Type} (P : ℕ[X]) {L m d G b h : α → ℕ}
    (pm : Poly L m) (pd : Poly L d) (pG : Poly L G) (pb : Poly L b) (ph : Poly L h) :
    Poly L (fun a => passH P (m a) (d a) (G a) (b a) (h a)) := by
  have pt := (pb.add pd).add pm
  have pp := Poly.eval P pt
  have px := (((Poly.const _ 2).mul pb).add (ph.add pp)).add (Poly.const _ 7)
  have pN := (Poly.const _ 4).mul ((Poly.const _ 4).mul ((Poly.const _ 1).add pm))
  exact (Poly.eval P (pt.add ph)).add (px.add (pN.gauss px (pG.mul pN)))

structure Scope where
  m : ℕ
  d : ℕ
  G : ℕ
  b : ℕ
  h : ℕ

def Envelopes (P H : ℕ[X]) := ∀ m d G b h : ℕ,
  passH P m d G b h ≤ H.eval (m+d+G+b+h)

theorem envelope (P : ℕ[X]) : ∃ H, Envelopes P H := by
  let L := fun a : Scope => a.m+a.d+a.G+a.b+a.h
  have a : Poly L Scope.m := Poly.basic fun a => by unfold L; omega
  have b : Poly L Scope.d := Poly.basic fun a => by unfold L; omega
  have c : Poly L Scope.G := Poly.basic fun a => by unfold L; omega
  have d : Poly L Scope.b := Poly.basic fun a => by unfold L; omega
  have h : Poly L Scope.h := Poly.basic fun a => by unfold L; omega
  obtain ⟨H,hH⟩ := pass_poly P a b c d h
  exact ⟨H, fun m d G b h => hH ⟨m,d,G,b,h⟩⟩

def spanH (P : ℕ[X]) (m d b h : ℕ) := h + m * increment P b d m

def laterH (P H : ℕ[X]) (m d G b h : ℕ) := H.eval (m+d+G+b+spanH P m d b h)

theorem later_le {P H : ℕ[X]} (hh : Envelopes P H) {l : ℕ} (hl : l ≤ m) :
    passH P m d G b (h + l*increment P b d m) ≤ laterH P H m d G b h :=
  (hh _ _ _ _ _).trans (eval_mono H
    (Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _) _))

end Rank2.Assembly
