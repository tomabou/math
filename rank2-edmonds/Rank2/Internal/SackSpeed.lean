import Rank2.Internal.ExposureSolve

/-! Combining the unrestricted solve with numerical exposure and
the principal calls preserves the five-halves bound. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack
open Cut Polynomial
open Rank2.Internal.Star (Rates Times Allowed)

variable {I : Type} {m h d L H w j i : I → ℕ} {F : I → Star.Fee} {s ε : ℝ}

theorem refresh_growth (m : I → ℕ) : Growth m 2 (fun i => refreshW (m i)) := by
  have hv : Growth m 2 (fun i => Read.dataW (m i) 4) := by
    refine (overhead m 64).mono (fun i => ?_)
    unfold Read.dataW Code.matCost
    nlinarith
  exact (hv.add (Star.area m cellsW)).add (Docket.prep_growth m)

theorem translate_growth (hs : 1 ≤ s) (hw : Growth m s w) :
    Growth m s (fun i => translateW (m i) (w i)) := by
  have hz : 0 ≤ s := by linarith
  exact ((hw.add ((((Growth.one m).lift hs).right 7).plus hz 1)).pre hz 1).pre hz 5

theorem finish_growth (hε : 0 < ε) (hf : Star.Costs m F ε)
    (hw : Growth m (5/2+ε) w) (hj : Growth m (5/2+ε) j) (hi : Growth m (5/2+ε) i) :
    Growth m (5/2+ε) (fun a => finishW (m a) (w a) (j a) (i a) (F a)) := by
  have hs : (2:ℝ) ≤ 5/2+ε := by linarith
  have hm := ((refresh_growth m).lift hs).add (atRoots_growth hs hw hj)
  have hp := (Bridge.point_growth hε hf.square hf.invert).lift (by linarith : 9/4+ε ≤ 5/2+ε)
  exact hi.add (hp.add (translate_growth (by linarith) hm))

theorem poly_moved (P Q : ℕ[X]) (pm : Poly L m) (ph : Poly L h) (pd : Poly L d) :
    Poly L (fun i => movedH P Q (m i) (h i) (d i)) := by
  have pc := ph.staticMax (cap normalBox)
  exact pc.envelope (poly_atRoots P pm pc pd (Poly.eval Q ((pc.add pd).add pm)))

theorem finish_poly (P Q T : ℕ[X]) (R : Rates) (t : I → Times)
    (pm : Poly L m) (ph : Poly L h) (pd : Poly L d) :
    Poly L (fun i => finishH P Q T (R.bill (m i) (t i)) (m i) (h i) (d i)) := by
  obtain ⟨_,pN,_,pG,pU⟩ := Star.rate_poly R t pm
  have pr := Poly.eval T ((ph.add pd).add pm)
  have pb := Star.poly_point pN pG pU (ph.add pr)
  exact pr.envelope (pb.envelope ((pb.add (poly_moved P Q pm pb pd)).add (Poly.const L 3)))

theorem finish_bits (P Q T : ℕ[X]) (R : Rates) :
    ∃ J : ℕ[X], ∀ m h d t, finishH P Q T (R.bill m t) m h d ≤ J.eval (h+d+m) := by
  let L := fun x : ℕ × ℕ × ℕ × Times => x.1+x.2.1+x.2.2.1
  have ph : Poly L (fun x => x.1) := Poly.basic (fun _ => by unfold L; omega)
  have pd : Poly L (fun x => x.2.1) := Poly.basic (fun _ => by unfold L; omega)
  have pm : Poly L (fun x => x.2.2.1) := Poly.basic (fun _ => by unfold L; omega)
  obtain ⟨J,hJ⟩ := finish_poly P Q T R (fun x => x.2.2.2) pm ph pd
  exact ⟨J,fun m h d t => hJ (h,d,m,t)⟩

structure Bill (R : Rates) (ε A B C : ℝ) where
  m : ℕ
  times : Times
  w : ℕ
  j : ℕ
  i : ℕ
  ok : Allowed R ε m times
  principal : (w:ℝ) ≤ A*(width m:ℝ)^(5/2+ε)
  focused : (j:ℝ) ≤ B*(width m:ℝ)^(5/2+ε)
  exposure : (i:ℝ) ≤ C*(width m:ℝ)^(5/2+ε)

theorem irregular (he : Expose.Reveal) (hε : 0 < ε)
    (hp : PrincipalSpeed (5/2+ε)) (hf : FocusSpeed (5/2+ε)) (ht : ExposeSpeed ε) :
    IrregularSpeed true (5/2+ε) := by
  obtain ⟨a,A,P,hA,ha⟩ := libraries hp (by linarith)
  obtain ⟨b,B,Q,hB,hb⟩ := hf
  obtain ⟨c,C,T,hC,hc⟩ := ht
  obtain ⟨k,R,hR⟩ := Star.available hε
  obtain ⟨J,hJ⟩ := finish_bits P Q T R
  let L := Bill R ε A B C
  let m := fun a : L => a.m
  have hw : Growth m (5/2+ε) (fun a => a.w) := ⟨A,hA,fun a => a.principal⟩
  have hj : Growth m (5/2+ε) (fun a => a.j) := ⟨B,hB,fun a => a.focused⟩
  have hi : Growth m (5/2+ε) (fun a => a.i) := ⟨C,hC,fun a => a.exposure⟩
  have hv := Star.allowed_costs (m := m) (R := R) (t := fun a => a.times) hε (fun a => a.ok)
  obtain ⟨D,hD,hd⟩ := finish_growth hε hv hw hj hi
  refine ⟨a+b+c+k,D,J,hD,?_⟩
  intro d m hm ht
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul] at ht
  have hk : width m ≤ width m ^ 2 := by
    rw [sq]; exact Nat.le_mul_of_pos_left _ (by unfold width; omega)
  have hk' := Nat.mul_le_mul_left k hk
  obtain ⟨q,w,hq,hw⟩ := ha d m (by omega)
  obtain ⟨U,j,hU,hj⟩ := hb d m hm (by omega)
  obtain ⟨f,i,hf,hi⟩ := hc d m hm (by omega)
  obtain ⟨E,t,hE,ht'⟩ := hR d m (by omega)
  let o : Fin m := ⟨0,by omega⟩
  exact ⟨_,_,finish_ok (o := o) hm hE.grid rfl he hq hU hE hf (fun h => hJ m h d t),
    hd ⟨m,t,w,j,i,ht',hw,hj,hi⟩⟩

theorem witness (h : Docket.Theory) (hε : 0 < ε)
    (hp : PrimeSpeed true (5/2+ε)) (hf : FocusSpeed (5/2+ε)) (ht : ExposeSpeed ε) :
    Internal.Speed ε :=
  Docket.witness h hε hp (irregular h.reveal hε (Principal.speed hε hp) hf ht)

end Rank2.Internal.Sack
