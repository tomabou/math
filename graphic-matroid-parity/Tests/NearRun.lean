import Tests.NearPhase
import Tests.NearCapacity
import Tests.NearSwitch
import GMP

/-!
# Both sides of the near switch attain the sharp number of batches

The same general implementation and the same length work for both stars.
All identifiers and dimensions are symbolic. No table is precomputed in
the proof. The bill of the repeated loop includes the final failed probe.
-/

namespace GMP.NearCapacity.Star

open GMP.Outer GMP.Panels

variable {k t p c n : ℕ} {C : ℝ} {P : Backend} {flag : Bool}

theorem certified_laws (h : Capped.Implements P c C) (k t : ℕ) (hp : 0 < p) :
    Capped.Laws P (graph k t p) c C := by
  have positive : 0 < N k t p := Nat.succ_pos _
  have labels : 0 < M k t p := by unfold M; omega
  have dense := (graph k t p).active_le_four
  have simple := (graph k t p).retained_le_fourth
  simp only [active k t hp,retained,Finset.card_univ,Fintype.card_fin] at dense simple
  exact h.2 _ _ positive labels dense simple _

theorem configured (h : Capped.Implements P c C)
    (hk : 0 < k) (hp : 3 ≤ p) (eq : N k t p = n)
    (fit : k ≤ Driver.layerCount n)
    (code : configure n (Driver.dist k) =
      ((Driver.dist k,1,3,flag),176+9*Time.width n)) :
    Sharp P k t p := by
  subst n
  have laws := certified_laws h k t (show 0 < p by omega)
  have conf := (configure_spec laws.vertices (show 0 < Driver.dist k from Nat.succ_pos _)).1
  rw [code] at conf
  have normal : Policy.limit (N k t p) (Driver.dist k) = 1 :=
    congrArg (fun a : Params => a.2.1) conf.symm
  have no : ¬Capped.third (N k t p) (Driver.dist k) := by
    rw [Capped.third,← conf]
    exact (by decide : (3:ℕ) ≠ 2)
  exact sharp laws hk hp fit (by rw [Capped.cap,Capped.limit,ite_eq_right no,normal])

/-- In each instance the prescribed length fits, the cap is one, the
bound on the number of gains equals t, the first screen falls through,
and the actual phase makes t full calls before its final underfilled call. -/
def AtSwitch (P : Backend) (k t p : ℕ) (flag : Bool) :=
  let n := N k t p
  let ℓ := Driver.dist k
  k ≤ Driver.layerCount n ∧
  configure n ℓ = ((ℓ,1,3,flag),176+9*Time.width n) ∧
  (n-1)/(ℓ+1) = t ∧
  Screen.probe (GMP.encode (graph k t p)) = none ∧
  Sharp P k t p

theorem attain (h : Capped.Implements P c C)
    (hk : 4 ≤ k) (hp : 3 ≤ p) (eq : N k (2*(2*k)-4) p = n)
    (dim : n = 2*(2*k)*(2*k) ∨ n = 2*(2*k)*(2*k)+1)
    (fit : k ≤ Driver.layerCount n)
    (code : configure n (Driver.dist k) =
      ((Driver.dist k,1,3,flag),176+9*Time.width n)) :
    AtSwitch P k (2*(2*k)-4) p flag := by
  have pos : 0 < k := by omega
  let t := 2*(2*k)-4
  have q := NearCapacity.quota (x:=2*k) (by omega) dim
  have pre := (passes t pos hp).1
  unfold AtSwitch
  dsimp only
  refine ⟨eq.symm ▸ fit,?_,?_,?_,configured h pos hp eq fit code⟩
  · rw [eq]; exact code
  · rw [eq]; exact q
  · rw [Screen.probe,Screen.observe,pre]
    rfl

/-- Both outcomes of the switch are reached in actual, costed phases
of one solver that satisfies the unrestricted original-input guarantee. -/
theorem switch :
    ∃ P : Backend, GMP.Solves (Capped.solver P) ∧
    ∃ k t : ℕ, 4 ≤ k ∧ t = 2*(2*k)-4 ∧
      N k t 6 = 2*(2*k)^2 ∧ N k t 7 = N k t 6 + 1 ∧
      Time.width (N k t 6) + 1 = NearSwitch.threshold ∧
      Time.width (N k t 7) = NearSwitch.threshold ∧
      AtSwitch P k t 6 false ∧ AtSwitch P k t 7 true := by
  obtain ⟨p,_,_,pos,ok⟩ := Shelf.assemble Records.short_program Press.two_name_program
    Third.three_name_program Sunrise.plain_program Sunrise.packed_program
  have h := Shelf.implementation Search.U1.nonneg pos Search.U1.correct ok
  obtain ⟨n,k,hk,dim,a,b,lo,hi,plain,packed⟩ := NearSwitch.adjacent_at
  let t := 2*(2*k)-4
  have n6 : N k t 6 = n := by
    have w := (dimensions hk 6).1
    rw [pow_two,← Nat.mul_assoc] at dim
    change N k t 6 + 6 = _ at w
    omega
  have n7 : N k t 7 = n+1 := by unfold N at n6 ⊢; omega
  exact ⟨_,Capped.solves h,k,t,hk,rfl,n6.trans dim,by rw [n7,n6],
    by rw [n6]; exact lo,by rw [n7]; exact hi,
    attain h hk (by decide) n6 (.inl (by rw [dim,pow_two,← Nat.mul_assoc])) a plain,
    attain h hk (by decide) n7 (.inr (by rw [dim,pow_two,← Nat.mul_assoc])) b packed⟩

/-- Exact phase bill at either side of the switch. T0 is the last
underfilled table, and the final failed probe is a separate call. -/
theorem price {P : Backend} {k t p : ℕ} {flag : Bool} (h : AtSwitch P k t p flag) :
    let n := N k t p
    let B := Capped.wrap P
    let ℓ := Driver.dist k
    let a := params n ℓ
    let start := (beginLayer P k t p).1
    ∃ I xs, (graph k t p).Maximum I ∧
       let u := board (graph k t p) I
       Series B a start u xs ∧ xs.length = t ∧
       phase B (k-1) start = (u,xs.sum + (B.table.run (a,u)).2 +
         (B.probe.run (ℓ,u)).2 + 5*t + 192 + 9*Time.width n) := by
  obtain ⟨_,cfg,_,_,main⟩ := h
  obtain ⟨I,xs,best,chain,len,work,_⟩ := main
  refine ⟨I,xs,best,chain,len,?_⟩
  rw [work]
  simp only [Series.bill,len,cfg,Prod.mk.injEq,true_and,params]
  omega

end GMP.NearCapacity.Star
