import Rank2.Reach.Collect

/-! Uniform polynomial peak, independent of the number of loop steps. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Reach
open Polynomial

variable {α : Type} {m L h b d : α → ℕ}

theorem dimension (hm : Poly L m) : Poly L (fun a => dim (m a)) :=
  (Poly.const L 4).mul ((Poly.const L 1).add hm)

theorem pdot (hm : Poly L m) (hb : Poly L b) (hh : Poly L h) :
    Poly L (fun a => dotH (m a) (b a) (h a)) :=
  ((hb.add hh).add ((dimension hm).mul ((hb.add hh).add (Poly.const L 6)))).add (Poly.const L 2)

theorem pinverse (G : ℕ) (hm : Poly L m) (hh : Poly L h) :
    Poly L (fun a => pivotH (m a) G (h a)) :=
  (dimension hm).solve ((Poly.const L G).mul ((Poly.const L 4).mul (dimension hm))) hh

theorem psample (G : ℕ) (hm : Poly L m) (hh : Poly L h) :
    Poly L (fun a => sampleH (m a) G (h a)) := by
  have h₂ := Poly.const L 2
  have hp := pinverse G hm ((h₂.add (pdot hm hh (hh.add h₂))).add (Poly.const L 3))
  exact pdot hm (hh.add h₂) (pdot hm hp hh)

theorem presolve (P Q : ℕ[X]) (G : ℕ) (hd : Poly L d) (hm : Poly L m) (hh : Poly L h) :
    Poly L (fun a => resolveH P Q (d a) (m a) G (h a)) := by
  have h₂ := Poly.const L 2
  have h₃ := Poly.const L 3
  have h₅ := Poly.const L 5
  have hv := (hh.add (Poly.const L 7)).add (Poly.eval P ((((hh.add h₅).add hd).add hm).add h₂))
  have he := (hv.add (pdot hm (pdot hm hv (hv.add h₂)) hv)).add h₃
  have ht := (pdot hm (pdot hm hv (pinverse G hm he)) hv).add h₅
  have hr := (hv.add ht).add h₂
  exact hr.add (Poly.eval Q (((hh.add hr).add hm).add h₂))

theorem ptest (P Q : ℕ[X]) (G : ℕ) (hd : Poly L d) (hm : Poly L m) (hh : Poly L h) :
    Poly L (fun a => testH P Q (d a) (m a) G (h a)) :=
  (pdot hm hh (((presolve P Q G hd hm hh).add hh).add (psample G hm hh))).add (Poly.const L 2)

theorem ptotal (P Q : ℕ[X]) (G : ℕ) (hd : Poly L d) (hm : Poly L m) (hh : Poly L h) :
    Poly L (fun a => totalH P Q (d a) (m a) G (h a)) := by
  have h₂ := Poly.const L 2
  have ha := (hh.add (psample G hm hh)).add h₂
  have hb := (h₂.add (pdot hm ha (pinverse G hm ha))).add (Poly.const L 3)
  exact ((ha.add hb).add (ptest P Q G hd hm hb)).add ha

theorem height_bound (P Q : ℕ[X]) (G : ℕ) :
    ∃ H : ℕ[X], ∀ d m h, totalH P Q d m G h ≤ H.eval (h+d+m) := by
  let L := fun i : ℕ × ℕ × ℕ => i.2.2 + i.1 + i.2.1
  have hd : Poly L Prod.fst := Poly.basic fun i => by unfold L; omega
  have hm : Poly L (fun i => i.2.1) := Poly.basic fun i => by unfold L; omega
  have hh : Poly L (fun i => i.2.2) := Poly.basic fun i => by unfold L; omega
  obtain ⟨H,hH⟩ := ptotal P Q G hd hm hh
  exact ⟨H,fun d m h => hH (d,m,h)⟩

end Rank2.Reach
