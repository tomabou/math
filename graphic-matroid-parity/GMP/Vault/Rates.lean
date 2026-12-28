import GMP.Vault.Choices

/-! # One polynomial bound for all archived coordinate calls -/

namespace GMP.Vault

open GMP.Cost GMP.Panels GMP.Queries GMP.Reduction.ArrayCode
open GMP.Near.Fixed GMP.Structures
open GMP.Tour.History (Data)
open GMP.Panels.Thick (Today Four Query)
open GMP.Panels.Dispatch (Request Keys)

variable {E Y W X Z A : Type} {n m k i j t b d c : ℕ}
  {G : Instance (Fin n) (Fin m)} {x : X} {z : Z}
  {unit : Thick.Device W Data}


open Ranks.Port (result)
open GMP.Console (sheet)
open Tracks (Badge)

variable {S : Type} {F : Thick.Device W Data} {fee : ℕ → ℕ} {u : State F}
  {book : Bundle F} {front : Static W} {a : S} {l r : Query}

structure Formulas (W : Type) (c : ℕ) : Prop where
  row : ∀ x, ((rowCode W).run x).2 ≤ c
  col : ∀ x, ((colCode W).run x).2 ≤ c
  mark : ∀ x, ((markCode W).run x).2 ≤ c
  first : ∀ x, (firstCode.run x).2 ≤ c
  column : ∀ x, (columnCode.run x).2 ≤ c
  axes : ∀ x, (axesCode.run x).2 ≤ c

theorem formulas (W : Type) : ∃ c, Formulas W c := by
  obtain ⟨a,p⟩ := (rowCode W).bounded
  obtain ⟨b,q⟩ := (colCode W).bounded
  obtain ⟨c,r⟩ := (markCode W).bounded
  obtain ⟨d,s⟩ := firstCode.bounded
  obtain ⟨e,t⟩ := columnCode.bounded
  obtain ⟨f,u⟩ := axesCode.bounded
  refine ⟨a+b+c+d+e+f,?_⟩
  constructor
  · exact fun x => (p x).trans (by omega)
  · exact fun x => (q x).trans (by omega)
  · exact fun x => (r x).trans (by omega)
  · exact fun x => (s x).trans (by omega)
  · exact fun x => (t x).trans (by omega)
  exact fun x => (u x).trans (by omega)

def limit (c k : ℕ) := c+(2*k+28)+c+3

def due (F : Thick.Device W Data) (c h : ℕ) :=
  limit c (F.coefficient*(h+1)^F.exponent)

theorem polynomial (F : Thick.Device W Data) (c : ℕ) : Poly (due F c) :=
  (((Poly.const c).add (((Poly.const 2).mul ((Poly.const F.coefficient).mul
    ((Poly.arg.add (Poly.const 1)).pow F.exponent))).add (Poly.const 28))).add
      (Poly.const c)).add (Poly.const 3)

theorem enough (F : Thick.Device W Data) (n c : ℕ) :
    limit c (F.cost n) ≤ due F c (Tracks.width n) := by
  have le : Time.width n ≤ Tracks.width n := by
    have fit := Tracks.clock_bound (Time.width n)
    exact le_trans (show Time.width n ≤ Bounds.bits (Time.width n) by
      unfold Bounds.bits; omega) fit
  unfold due limit Thick.Device.cost Thick.price
  gcongr

def feed (F : Thick.Device W Data) (total : Thick.Total F F.cost) (_a : Formulas W c) :
    Depth.Feed (State F) :=
  ⟨run F (rowCode W) firstCode,run F (colCode W) columnCode,run F (markCode W) axesCode,
    run_checked _ _ total,run_checked _ _ total,run_checked _ _ total,due F c,polynomial F c⟩
end GMP.Vault
