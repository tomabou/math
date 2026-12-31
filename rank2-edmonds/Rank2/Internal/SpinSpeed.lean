import Rank2.Internal.SpinWork
import Rank2.Fast.AvoidBound

/-! Uniform height and operation bounds for the two-coordinate
continuation. Combined scalar and constructive internal contracts. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack.Spin
open Cut Polynomial
variable {I : Type} {L m h j d : I → ℕ} {ε : ℝ}

theorem poly_amount (pm : Poly L m) : Poly L (fun i => amount (m i)) :=
  ((pm.mul (pm.mul (Poly.const L (Fintype.card Goal)))).add
    (Poly.const L samples)).mono (fun _ => (amount_eq _).le)

theorem poly_draw (P : ℕ[X]) (pm : Poly L m) (ph : Poly L h) :
    Poly L (fun i => drawH P (m i) (h i)) := by
  have hp := (ph.staticMax coeffW).envelope (ph.staticMax (cap exclude))
  exact (ph.envelope hp).envelope (Poly.eval P ((ph.add (poly_amount pm)).add hp))

theorem poly_change (ph : Poly L h) (B : Bool) :
    Poly L (fun i => changeH (h i) B) := by
  have hp := ph.staticMax (cap (deltas B))
  have hu := ((Poly.const L 2).mul ((hp.add (Poly.const L 12)).add
    (Poly.const L 3))).add (Poly.const L 2)
  exact hu.envelope (ph.staticMax (cap (evaluator B)))

theorem poly_raised (ph : Poly L h) (B : Bool) :
    Poly L (fun i => raisedH (h i) B) :=
  (poly_change ph B).staticMax (cap normalBox)

theorem poly_test (ph : Poly L h) (pj : Poly L j) (B : Bool) :
    Poly L (fun i => testH (h i) (j i) B) := by
  have pc := poly_change ph B
  exact pc.envelope ((pc.add ((poly_raised ph B).envelope pj)).add (Poly.const L 3))

theorem poly_search (ph : Poly L h) : Poly L (fun i => searchH (h i)) :=
  (ph.staticMax (cap (Read.test 2))).envelope ((Docket.poly_produce 2 ph).envelope
    (Poly.const L 2))

theorem poly_partial (P : ℕ[X]) (pm : Poly L m) (ph : Poly L h) (pd : Poly L d)
    (B : Bool) : Poly L (fun i => partialH P (m i) (h i) (d i) B) := by
  have pc := poly_raised ph B
  exact poly_test ph ((poly_search pc).envelope (poly_sub P pm pc pd)) B

theorem poly_principal (P : ℕ[X]) (pm : Poly L m) (ph : Poly L h) (pd : Poly L d) :
    Poly L (fun i => principalH P (m i) (h i) (d i)) := by
  have hs := poly_raised ph true
  have hb := hs.envelope (Poly.const L 12)
  have ht := poly_test ph (poly_single P pm hs pd) true
  have he := (poly_partial P pm ph pd false).envelope (poly_partial P pm ph pd true)
  exact ((Poly.const L 2).envelope he).envelope (hb.envelope ((Poly.const L 2).envelope ht))

theorem poly_solve (P Q : ℕ[X]) (pm : Poly L m) (ph : Poly L h) (pd : Poly L d) :
    Poly L (fun i => solveH P Q (m i) (h i) (d i)) := by
  have pa := ph.staticMax (cap probeSelect)
  exact pa.envelope ((poly_draw Q pm pa).envelope (poly_principal P pm pa pd))

theorem bits (P Q : ℕ[X]) : ∃ J : ℕ[X], ∀ m h d, solveH P Q m h d ≤ J.eval (h+d+m) := by
  let L := fun x : ℕ × ℕ × ℕ => x.1+x.2.1+x.2.2
  have ph : Poly L (fun x => x.1) := Poly.basic (fun _ => by unfold L; omega)
  have pd : Poly L (fun x => x.2.1) := Poly.basic (fun _ => by unfold L; omega)
  have pm : Poly L (fun x => x.2.2) := Poly.basic (fun _ => by unfold L; omega)
  obtain ⟨J,hJ⟩ := poly_solve P Q pm ph pd
  exact ⟨J,fun m h d => hJ (h,d,m)⟩

structure Bill (ε A B : ℝ) where
  m : ℕ
  w : ℕ
  j : ℕ
  principal : (w:ℝ) ≤ A*(width m:ℝ)^(5/2+ε)
  draw : (j:ℝ) ≤ B*(width (amount m):ℝ)^(1+ε/2)

theorem budget {a b m d : ℕ} (hd : (a + b*factor + 23)*width m ^ 2 ≤ d) :
    a * width m ^ 2 ≤ d ∧ b * width (amount m) ≤ d ∧ 23 ≤ d := by
  have hv := Nat.mul_le_mul_left b (amount_bound m)
  rw [← mul_assoc] at hv
  rw [add_mul,add_mul] at hd
  have hn : 0 < width m ^ 2 := by unfold width; positivity
  have ht := Nat.le_mul_of_pos_right 23 hn
  omega

theorem speed (hε : 0 < ε) (hp : PrincipalSpeed (5/2+ε)) :
    FocusSpeed (5/2+ε) := by
  obtain ⟨a,A,P,hA,ha⟩ := libraries hp (by linarith)
  obtain ⟨b,B,Q,hB,hb⟩ := Fast.avoidance 48 (half_pos hε)
  obtain ⟨J,hJ⟩ := bits P Q
  let L := Bill ε A B
  let m := fun i : L => i.m
  have hw : Growth m (5/2+ε) (fun i => i.w) := ⟨A,hA,fun i => i.principal⟩
  have hj : Growth (fun i => amount (m i)) (1+ε/2) (fun i => i.j) := ⟨B,hB,fun i => i.draw⟩
  obtain ⟨D,hD,hd⟩ := solve_growth hε hw hj
  refine ⟨a+b*factor+23,D,J,hD,?_⟩
  intro d m hm hv
  obtain ⟨h₁,h₂,h₃⟩ := budget hv
  obtain ⟨q,w,hq,hw⟩ := ha d m h₁
  obtain ⟨F,j,hf,hj⟩ := hb d (amount m) h₂
  let o : Fin m := ⟨0,by omega⟩
  refine ⟨solve h₃ o q F,solveW m w j,?_,hd ⟨m,w,j,hw,hj⟩⟩
  intro K _ _ g h z a C b hi n s r τ hr he
  exact (solve_ok hi h₃ (o := o) rfl hq hf s r τ hr he).weaken le_rfl (hJ m h d)

end Rank2.Internal.Sack.Spin

namespace Rank2.Internal
open Cut

theorem witness_speed {ε : ℝ} (ht : Docket.Theory) (hε : 0 < ε)
    (hp : PrimeSpeed true (5/2+ε)) (he : ExposeSpeed ε) : Speed ε :=
  Sack.witness ht hε hp (Sack.Spin.speed hε (Principal.speed hε hp)) he

theorem decision_speed {ε : ℝ} (ht : Docket.Theory) (hε : 0 < ε)
    (hp : PrimeSpeed false (9/4+ε)) : Decision.Speed ε :=
  Docket.decision ht hε hp

end Rank2.Internal

