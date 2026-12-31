import Rank2.Merge.RopeBounds
import Rank2.Merge.Pick

/-! Polynomial height bounds for a one-variable merge. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Merge
open Matrix Transfer Run

variable {K : Type} [Field K] {d c r s u w h b : ℕ} {g : Gauge K}
variable {n t k v m l : ℕ} {ε : ℝ}
open Internal Fast Polynomial Code
variable {P : ℕ[X]}

def capacity (c : ℕ) := 4 * Test.size c
def space (t u : ℕ) := width t * width u

def endH (P Q : ℕ[X]) (b r c n m h : ℕ) :=
  loadW c*(h+1) + nonzeroH P Q b r (Test.size c) n m (loadW c*(h+1))

structure Param (c : ℕ) where
  t : ℕ
  u : ℕ
  n : ℕ
  m : ℕ
  b : ℕ
  h : ℕ
  hn : n ≤ 2*space t u
  hm : m ≤ capacity c*space t u

theorem end_bits (P Q : ℕ[X]) (r c : ℕ) :
    ∃ R : ℕ[X], ∀ t u n m, n ≤ 2*space t u → m ≤ capacity c*space t u →
      ∀ b h, endH P Q b r c n m h ≤ R.eval (b+h+t+u) := by
  let L := fun a : Param c => a.b+a.h+a.t+a.u
  have ht : Poly L Param.t := Poly.basic fun _ => by unfold L; omega
  have hu : Poly L Param.u := Poly.basic fun _ => by unfold L; omega
  have hb : Poly L Param.b := Poly.basic fun _ => by unfold L; omega
  have hh : Poly L Param.h := Poly.basic fun _ => by unfold L; omega
  have h₁ := Poly.const L 1
  have h₂ := Poly.const L 2
  have hw := (h₁.add ht).mul (h₁.add hu)
  have hn : Poly L Param.n := (h₂.mul hw).mono Param.hn
  have hm : Poly L Param.m := ((Poly.const _ (capacity c)).mul hw).mono Param.hm
  have hk := Poly.const L (Test.size c)
  have hr := Poly.const L (r+1)
  have h₀ := (Poly.const L (loadW c)).mul (hh.add h₁)
  have ha := ((h₀.mul ((hr.mul hr).mul hk)).add hk).add hr
  have hx : Poly L (fun a => H r (Test.size c) a.n (loadW c*(a.h+1))) := by
    simpa only [H,pow_two] using ha.mul (hn.mul hn)
  have hl := hk.mul hn
  have hd := hx.add h₂
  have hp := Poly.eval P ((hb.add hl).add hd)
  have hz := (((((hx.add hx).add (h₂.mul hl)).add h₂).add (Poly.const _ 3)).mul hr)
  have hq := Poly.eval Q ((hb.add hm).add (hb.add hd))
  obtain ⟨R,hR⟩ := h₀.add ((((hp.add hz).add h₂).add hd).add hq)
  exact ⟨R,fun t u n m hn hm b h => hR ⟨t,u,n,m,b,h,hn,hm⟩⟩

end Rank2.Merge
