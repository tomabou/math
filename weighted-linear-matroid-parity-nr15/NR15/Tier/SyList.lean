import NR15.Tier.SyBill
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Solo
open NR53 Classical
variable {F : Type} [Field F] {l m n k i j t d e b : ℕ}
  {x y : F} {u v a z : F × F} {p q : ℤ}
variable {A : ArrayIn F} {s s' : State F} {r r' : Arc F} {g h : Mode F}
variable [DecidableEq F] {f : Forecast F} {o w : State F}
variable {J : Type*} {T : J → ℝ}
  (q₀ : Budget T) {B : J → ArrayIn F} (q₁ : ∀ i, ((B i).1:ℝ) ≤ T i)
  (x₀ : J → State F) (y₀ : J → Mode F) (cap : J → ℕ)


def zeroState (F : Type) [Field F] : State F := (0,(0,0,0),(0,0,0),0,0)
def blank (F : Type) [Field F] : Ticket F := (zeroState F,(0,0),0)
def file (f : Forecast F) := scan (fun _ => blank F) (fun i a => store a i (f i))

theorem filed (p : i < n) : file f n i = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    change store (file f n) n (f n) i = _
    by_cases y : i = n
    · rw [y,store_same]
    rw [store,ite_eq_right y,ih (by omega)]

theorem Trail.list (q : Trail f t k) : Trail (file f 6) t k := by
  have m := q.bound
  refine ⟨m,?_,?_⟩
  · intro i b
    rw [filed (by omega : i < 6)]
    exact q.before i b
  rw [filed (by omega : k < 6)]
  exact q.here

theorem Visit.list (u : Visit A o n w) :
    client (file (route A o n) 6) (time w) = client (route A o n) (time w) := by
  obtain ⟨k,s,g,d,q⟩ := u
  rw [q.path.list.current,q.path.current,filed (Nat.lt_succ_of_le q.path.bound)]

theorem list_message : Message (file f 6) t ↔ Message f t := by
  constructor
  · rintro ⟨i,b,u⟩
    rw [filed (Nat.lt_succ_of_le b)] at u
    exact ⟨_,b,u⟩
  rintro ⟨i,b,u⟩
  exact ⟨_,b,by rw [filed (Nat.lt_succ_of_le b),u]⟩

include q₀ q₁ in
theorem pay_file (m : ℕ) :
    Paid F (fun i => ((B i,x₀ i),cap i)) (fun i =>
      file (route (B i) (x₀ i) (cap i)) m) T := by
  induction m with
  | zero =>
    exact ((show Fixed F (fun _ : Prep F × ℕ => blank F) by wireStep).empty).paid _ q₀
  | succ j p =>
    have a := p.pair (pay_route q₀ q₁ x₀ cap j)
    have d : Fixed F (fun z : Forecast F × Ticket F => store z.1 j z.2) := by wireStep
    exact a.seq (d.paid _ q₀)

theorem fixed_client : Fixed F (fun x : Forecast F × ℕ => client x.1 x.2) := by
  have v : Fixed F (fun x : (Forecast F × ℕ) × ℕ =>
      if (x.1.1 x.2).2.1.1 < 3 ∧ 0 < (x.1.1 x.2).2.2 ∧ leave (x.1.1 x.2) ≤ x.1.2
      then x.2+1 else x.2) := by wireStep
  have h (k : ℕ) : Fixed F (fun z : Forecast F × ℕ =>
      scan 0 (fun _ j => if (z.1 j).2.1.1 < 3 ∧ 0 < (z.1 j).2.2 ∧ leave (z.1 j) ≤ z.2
        then j+1 else j) k) := by
    induction k with
    | zero => exact .num 0
    | succ k ih => exact (Fixed.var.pair ih).seq v
  exact Fixed.var.fst.get (h 5)

end NR15.Solo
