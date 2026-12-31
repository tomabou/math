import Rank2.Reduce.Rate

/-! The peak bound used as the invariant when a saved forest is cloned. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

namespace Square
open Elim
variable {α : Type} {L h u z t : α → ℕ}

theorem phigh (G : ℕ) (hm : Poly L u) (hh : Poly L h) (ht : Poly L t) :
    Poly L (fun i => high (u i) G (h i) (t i)) :=
  (dimension hm).product ((Poly.const L G).mul (dimension hm)) hh ht

theorem pshift (G : ℕ) (hm : Poly L u) (hh : Poly L h) :
    Poly L (fun i => shiftH (u i) G (h i)) := by
  have h₂ := Poly.const L 2
  exact phigh G hm (hh.add h₂)
    (pinverse G hm ((h₂.add (phigh G hm hh (hh.add h₂))).add (Poly.const L 3)))

theorem player (G : ℕ) (hm : Poly L u) (hh : Poly L h) :
    Poly L (fun i => layer (u i) G (h i)) := by
  have ha := phigh G hm (phigh G hm hh (pshift G hm hh)) hh
  exact ((hh.add ha).add (Poly.const L 3)).add (((hm.add (Poly.const L 1))).mul
    (((Poly.const L 2).mul hh).add (Poly.const L 7)))

theorem pbump (P : ℕ[X]) (hn : Poly L u) (hh : Poly L h) :
    Poly L (fun i => Keys.bump P (u i) (h i)) := by
  have hv := (hh.add hh).add (Poly.const L 3)
  exact hv.add (Poly.eval P ((hh.add hn).add hv))

theorem preport (P : ℕ[X]) (G : ℕ) (hm : Poly L u) (hh : Poly L h) :
    Poly L (fun i => reportH P (u i) G (h i)) := by
  have h₂ := Poly.const L 2
  have h₃ := Poly.const L 3
  have hb := phigh G hm ((h₂.add (phigh G hm (pshift G hm hh) hh)).add h₃) hh
  have hg := (h₂.add (phigh G hm hb (pinverse G hm hb))).add h₃
  exact pbump P (h₂.mul hm) ((hg.add hh).add h₂)

structure HArgs where
  d : ℕ
  m : ℕ
  p : ℕ
  h : ℕ
  side : p ≤ dim m

theorem height_bound (E J H : ℕ[X]) (G : ℕ) :
    ∃ P : ℕ[X], ∀ d m p h : ℕ, p ≤ dim m →
      highWater E J H d m p G h ≤ P.eval (h+d+m) := by
  let s := fun a : HArgs => a.h + a.d + a.m
  have hd : Poly s HArgs.d := Poly.basic fun i => by unfold s; omega
  have hm : Poly s HArgs.m := Poly.basic fun i => by unfold s; omega
  have hh : Poly s HArgs.h := Poly.basic fun i => by unfold s; omega
  have hp : Poly s HArgs.p := (dimension hm).mono fun i => i.side
  have hv := player G hm hh
  have hf := hh.add (Poly.eval J ((hv.add hm).add hp))
  have hk := (hv.add (Poly.eval E (((hh.add hv).add hm).add hd))).add
    (hf.add (preport H G hm hf))
  obtain ⟨P,hP⟩ := hk
  exact ⟨P,fun d m p h hs => hP ⟨d,m,p,h,hs⟩⟩
end Square
end Rank2.Local
