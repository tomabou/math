import NR53.NextData

/-! Per inspection time, with every trial and every write counted. -/
set_option autoImplicit false
namespace NR53.Front
section
variable {I : Type*} {F : Type} [Field F] [DecidableEq F] {T : I → ℝ}
  {x : I → Packet F} {z : I → MapData F} {t : I → ℕ}

def visitTime (x : Packet F) : ℝ :=
  aspect x.1.1.1 + (x.1.1.1.1.1+1:ℝ)*(x.2.1+1:ℝ)

omit [Field F] [DecidableEq F] in
theorem smaller (x : Packet F) : aspect x.1.1.1 ≤ visitTime x :=
  le_add_of_nonneg_right (by positivity)

abbrev Commit (F : Type) := Packet F × MapData F × ℕ

theorem paid_send :
    Paid F (fun i => (x i,z i,t i)) (fun i => send (x i) (z i) (t i))
      (fun i => visitTime (x i)) := by
  let b := fun i => (x i,z i,t i)
  have v (i) := smaller (x i)
  have h : Budget (fun i => visitTime (x i)) :=
    fun i => (aspect_bound _).trans (v i)
  have l (i) := aspect_box (x i).1.1.1
  have n := fun i => (l i).2.1.trans (v i)
  have u := Fixed.var (F := F) (X := Commit F)
  have y := Fixed.var (F := F) (X := Commit F × ℕ)
  have r := Fixed.var (F := F) (X := (Commit F × ℕ) × ℕ)
  have a := u.fst.fst.fst.fst
  have f := y.fst.fst.fst.fst.fst
  have g := y.fst.snd.fst
  have q := r.fst.fst.snd.fst
  have i := r.fst.snd
  have j := r.snd
  have w := (wide_at_cost g y.snd).branch (mark_cost g y.snd) (f.snd.fst.get y.snd)
  have e := Fixed.by_test ((mark_cost q i).eq (mark_cost q j)) (.lit 0)
    (bend_cost r.fst.fst.fst.fst.fst.fst q i j)
  have k := a.fst.fst.payTab (.num 0) w b h n
  have p := a.fst.snd.payRect a.fst.fst e b h (fun i =>
    ⟨(l i).1.trans (v i),n i,(l i).2.2.trans (v i)⟩)
  have c := a.fst.fst.payTab (.lit 0) (ray_cost f g y.snd) b h n
  have m := a.fst.fst.payTab (.int 0)
    ((y.fst.fst.fst.fst.snd.get y.snd).plus
      (y.fst.snd.snd.scale (rate_cost g y.snd))) b h n
  have y' := (a.fst.paid b h).pair (k.pair (p.pair c))
  have r' := u.fst.fst.snd
  have d := (r'.fst.minus u.snd.snd.asInt).pair
    ((r'.snd.fst.dec u.snd.snd).pair r'.snd.snd)
  have next := (y'.pair m).pair (d.paid b h)
  have rule := r.fst.fst.fst.snd.snd.get i
  have rows := u.fst.snd.fst.payRect a.fst.fst
    ((rule.get j).sub ((factor_cost q j).mul (rule.get (mark_cost q j)))) b h
    (fun j => by
      have z : ((x j).1.1.1.1.1+1:ℝ)*((x j).2.1+1:ℝ) ≤ visitTime (x j) :=
        le_add_of_nonneg_left (zero_le_one.trans (aspect_bound _))
      change ((x j).2.1:ℝ) ≤ _ ∧ _ ∧ ((x j).2.1:ℝ)*(x j).1.1.1.1.1 ≤ _
      have hz : (0:ℝ) ≤ ((x j).2.1:ℝ)*(x j).1.1.1.1.1 := by positivity
      exact ⟨by nlinarith,n j,by nlinarith⟩)
  exact next.pair ((u.fst.snd.fst.paid b h).pair rows)

end

/-! A bounded clock for an interval with no earlier openings.
Waiting after the horizon has been reached is an identity step. -/
section
variable {I : Type*} {F : Type} [Field F] [DecidableEq F]

def rounds (x : Packet F) : ℕ :=
  let n := x.1.1.1.1.1
  let q := x.1.2.2.1
  q - (q - 7*n*(n+1)) + 1

def finish (x : Packet F) := go^[rounds x] x

def clockCost (x : Packet F) : ℝ := rounds x * visitTime x

omit [Field F] [DecidableEq F] in
theorem rounds_eq (x : Packet F) :
    rounds x = min x.1.2.2.1 (7*x.1.1.1.1.1*(x.1.1.1.1.1+1))+1 := by
  dsimp [rounds]; omega

end

end NR53.Front
