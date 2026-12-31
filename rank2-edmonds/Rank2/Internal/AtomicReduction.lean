import Rank2.Internal.Charges
import Rank2.Internal.Speed

/-! A cost-preserving reduction from the arbitrary connected scalar
subproblem to the connected atomic subproblem. Both output variants
are supported. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut
open Polynomial

theorem from_bits (P : ℕ[X]) :
    ∃ Q : ℕ[X], ∀ m d c h, fromH P m d c h ≤ Q.eval (c+h+d+m) := by
  let L := fun a : ℕ × ℕ × ℕ × ℕ => a.1+a.2.1+a.2.2.1+a.2.2.2
  have pc : Poly L (fun a => a.1) := Poly.basic (fun _ => by unfold L; omega)
  have ph : Poly L (fun a => a.2.1) := Poly.basic (fun _ => by unfold L; omega)
  have pd : Poly L (fun a => a.2.2.1) := Poly.basic (fun _ => by unfold L; omega)
  have pm : Poly L (fun a => a.2.2.2) := Poly.basic (fun _ => by unfold L; omega)
  have p₂ := Poly.const L 2
  have p₃ := Poly.const L 3
  have pt := (ph.add pc).add p₂
  have p₁₂ := Poly.const L 12
  have pb := Poly.eval P ((pt.add pd).add pm)
  have psc := (pm.mul ((pb.add p₁₂).add p₃)).add p₂
  have psub := p₁₂.add ((pt.envelope pb).envelope (pb.envelope psc))
  have pdet := pt.staticMax (cap (Read.test 4))
  have pprod := ((Poly.const L 4).mul
    (((pt.staticMax (cap (Frag.choose 4))).add p₁₂).add p₃)).add p₂
  have ppart := (pt.envelope ((pt.staticPart (cap Gate.probe)).envelope
    (pt.staticPart (cap Gate.edge)))).envelope p₁₂
  have pp := pt.envelope (pdet.envelope (pprod.envelope (ppart.envelope psub)))
  obtain ⟨Q,hQ⟩ := pp
  exact ⟨Q,fun m d c h => hQ (c,h,d,m)⟩

theorem AtomSpeed.uniform {need : Bool} {s : ℝ} (ha : AtomSpeed need s) (hs : 2 ≤ s) :
    UniformSpeed need s := by
  classical
  obtain ⟨c,D,P,hD,hat⟩ := ha
  obtain ⟨Q,hQ⟩ := from_bits P
  obtain ⟨E,hE,he⟩ := from_growth hD hs
  refine ⟨c+6,E,Q,hE,?_⟩
  intro d m hd
  suffices ∃ q : Solver d m, Uniform need q (fromW m (price D s m)) Q by
    obtain ⟨q,hq⟩ := this; exact ⟨q,_,hq,he m⟩
  · by_cases hm : 0 < m
    · have hd' : 6 ≤ d := by
        rw [Nat.add_mul] at hd
        have := pow_pos (by unfold width; omega : 0 < width m) 2
        omega
      have hall (k) : ∃ w, ∀ _ : k ≤ m, ∃ q : Atom d k,
          AtomCorrect need q w P ∧ (w:ℝ) ≤ D*(width k:ℝ)^s := by
        by_cases hk : k ≤ m
        · have hc : c * width k ^ 2 ≤ d := by
            refine le_trans (Nat.mul_le_mul (Nat.le_add_right c 6)
              (Nat.pow_le_pow_left ?_ 2)) hd
            exact Nat.add_le_add_left hk 1
          obtain ⟨q,w,hq,hw⟩ := hat d k hc
          exact ⟨w,fun _ => ⟨q,hq,hw⟩⟩
        · exact ⟨0,fun h => False.elim (hk h)⟩
      choose w hw using hall
      choose q hq hq' using hw
      exact ⟨_,fromAtoms_ok (q := q) hq hd' (zero := ⟨0,hm⟩) rfl
        (fun k hk => tariff_ok hD hs hk (hq' k hk)) (hQ m d)⟩
    · refine ⟨noWitness m,?_⟩
      intro K _ _ g c' h z T
      exact False.elim (hm (Nat.zero_lt_of_lt T.root.isLt))

theorem AtomSpeed.witness {ε : ℝ} (ha : AtomSpeed true (5/2+ε)) (hε : 0 < ε) :
    WitnessSpeed ε := by
  obtain ⟨c,D,P,hD,h⟩ := ha.uniform (by linarith)
  refine ⟨c,D,P,hD,?_⟩
  intro d m hd
  obtain ⟨q,w,hq,hw⟩ := h d m hd
  exact ⟨q,w,hq.witness,hw⟩

theorem AtomSpeed.speed {ε : ℝ} (ha : AtomSpeed true (5/2+ε)) (hε : 0 < ε) :
    Speed ε := Bridge.speed hε (ha.witness hε)

theorem AtomSpeed.decision {need : Bool} {ε : ℝ} (ha : AtomSpeed need (9/4+ε)) (hε : 0 < ε) :
    Decision.Speed ε := by
  obtain ⟨c,D,P,hD,h⟩ := ha.uniform (by linarith)
  refine ⟨c,D,P,hD,?_⟩
  intro d m hd
  obtain ⟨q,w,hq,hw⟩ := h d m hd
  exact ⟨_,w,hq.decision,hw⟩

end Rank2.Internal.Cut

