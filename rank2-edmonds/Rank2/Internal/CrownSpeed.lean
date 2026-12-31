import Rank2.Internal.CrownMachine

/-! Time and scalar-height bounds for the prime star solver. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Crown
open Polynomial Rank2.Internal.Star
variable {I : Type} {m n h u : I → ℕ} {s ε : ℝ}

theorem costs (hs : 2 ≤ s) (hn : Growth m s n) :
    Growth m s (fun i => work (m i) (n i)) := by
  have ht : 0 ≤ s := by linarith
  have hv : (0:ℝ) ≤ 1 := by norm_num
  have hq := ((Growth.one m).mul ((((Growth.one m).right 13).plus hv 1).plus hv 1)).lift
    (show (1:ℝ)+1 ≤ s by linarith)
  have hp := (((Board.assemble_growth m).lift hs).plus ht 1).pre ht 1
  have hu := (((Panel.finish_growth hs hn).plus ht 107).pre ht 1).pre ht 1
  exact hq.add (hp.add ((Panel.initial_growth hs hn).add hu))

theorem heights (P : ℕ[X]) (pm : Poly u m) (ph : Poly u h) :
    Poly u (fun i => peak (m i) (h i) P) := by
  have pb := poly_assemble ph
  have pt := poly_peak pb
  have pq := (Poly.const u 2).mul (pm.mul pm)
  have ps := (pt.envelope (pb.envelope pt)).envelope (Poly.eval P ((pb.add pq).add pt))
  exact ph.envelope (pb.envelope (pt.envelope
    ((Poly.const u 12).envelope (ps.envelope pt))))

theorem bits (P : ℕ[X]) : ∃ Q : ℕ[X], ∀ m d h,
    peak m h P ≤ Q.eval (h+d+m) := by
  let u := fun i : ℕ × ℕ × ℕ => i.1+i.2.1+i.2.2
  have ph : Poly u (fun i => i.1) := Poly.basic (fun _ => by unfold u; omega)
  have pm : Poly u (fun i => i.2.2) := Poly.basic (fun _ => by unfold u; omega)
  obtain ⟨Q,hQ⟩ := heights P pm ph
  exact ⟨Q,fun m d h => hQ (h,d,m)⟩

theorem speed (hε : 0 < ε) : Cut.CrownSpeed ε := by
  obtain ⟨c,D,P,hD,h⟩ := library_speed hε
  obtain ⟨Q,hQ⟩ := bits P
  let I := {i : ℕ × ℕ // (i.2:ℝ) ≤ D*(width i.1:ℝ)^(9/4+ε)}
  let m := fun i : I => i.val.1
  let n := fun i : I => i.val.2
  have hi : Growth m (9/4+ε) n := ⟨D,hD,fun i => i.property⟩
  obtain ⟨E,hE,he⟩ := costs (by linarith) hi
  refine ⟨c+threshold,E,Q,hE,?_⟩
  intro d l hl hd
  have hw := Nat.le_mul_of_pos_right (c+threshold)
    (show 0 < width l ^ 2 by unfold width; positivity)
  obtain ⟨L,w,hL,hw'⟩ := h d l (by omega)
  exact ⟨run hl L,work l w,run_ok hl (by omega) hL (hQ l d),he ⟨(l,w),hw'⟩⟩

end Rank2.Internal.Crown

