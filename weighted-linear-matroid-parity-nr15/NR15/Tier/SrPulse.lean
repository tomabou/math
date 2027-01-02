import NR15.Tier.SrPixel

/-! One uncut step using a full interface panel, without materializing
a new dense stack at any push or paying for unused movements. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen
open NR53 Finset Matrix NR53.Skew NR53.Skew.Hubs NR53.Wedge
open NR53.Phys NR53.Front NR53.Front.Look NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F] {n a m : ℕ}
  {I : Type*} {T : I → ℝ} {z y : Cabinet F} {f g : Grid F}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {A C : Matrix (Fin n) (Fin n) F}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)} {root : Fin n → Fin n}
  {w : Look R z P}

abbrev Flat (F : Type) := Cabinet F × Grid F

def read (s : Flat F) := travel (armed (plug s.1 s.2))

def pulse (s : Flat F) : Flat F :=
  (round s.1 (read s),advance s.1 (read s) s.2)

theorem step (w : Look R z P)
    (q : Uncut A root (piles n z) (Wedge.home R) D.B C M)
    (v : Depicts (rows z) C D.c f) (l : Bounded z) :
    read (thin z,f) = nextCmd z ∧
    (pulse (thin z,f)).1 = thin (hopBack z) ∧
    Depicts (rows (hopBack z)) (jump w C) w.peel.family.c (pulse (thin z,f)).2 := by
  have d : read (thin z,f) = nextCmd z := scan_eq w.state q v l
  rw [pulse,d]
  exact ⟨rfl,round_eq z,advance_ok w v⟩

theorem room (z : Cabinet F) :
    (rows z:ℝ) ≤ cost z ∧ (cols z:ℝ) ≤ cost z ∧ (rows z:ℝ)*cols z ≤ cost z := by
  unfold cost
  constructor
  · exact (le_add_of_nonneg_right zero_le_one).trans (le_mul_of_one_le_right (by positivity) (by simp))
  constructor
  · exact (le_add_of_nonneg_right zero_le_one).trans (le_mul_of_one_le_left (by positivity) (by simp))
  exact mul_le_mul (by simp) (by simp) (by positivity) (by positivity)

theorem paid_mask (s : I → Flat F) :
    Paid F s (fun i => mask (s i).1 (s i).2) (fun i => cost (s i).1) := by
  have x := Fixed.var (F:=F) (X:=Flat F)
  have n := x.fst.fst.fst.fst.fst.fst
  have y := Fixed.var (F:=F) (X:=(Flat F × ℕ) × ℕ)
  have p := y.fst.fst.fst.fst.fst.fst.fst.snd.fst
  have q := (y.fst.fst.snd.get (y.fst.snd.inc (.num 1))).get (y.snd.inc (.num 1))
  exact n.snd.payRect n.fst (Fixed.by_test ((p.get y.fst.snd).eq (p.get y.snd)) (.lit 0) q)
    s (fun _ => budget _) (fun _ => room _)

theorem paid_plug (s : I → Flat F) :
    Paid F s (fun i => plug (s i).1 (s i).2) (fun i => cost (s i).1) := by
  have x := Paid.input (F:=F) (a:=s) (T:=fun i => cost (s i).1)
  have y := x.fst
  have u := y.fst.fst.fst.fst
  have t := u.fst.pair (u.snd.fst.pair ((paid_mask s).pair u.snd.snd.snd))
  exact (((t.pair y.fst.fst.fst.snd).pair y.fst.fst.snd).pair y.fst.snd).pair y.snd

theorem paid_read (s : I → Flat F) :
    Paid F s (fun i => read (s i)) (fun i => cost (s i).1) := by
  let u := fun i => plug (s i).1 (s i).2
  have q := (paid_plug s).seq (arm_paid (x:=u) (fun _ => budget _)
    (fun i => (room (s i).1).2.1))
  exact q.seq ((travel_cost _).mono (fun i => (mul_comm _ _).le))

theorem paid_round (x : I → Cabinet F) (c : I → Command F) :
    Paid F (fun i => (x i,c i)) (fun i => round (x i) (c i)) (fun i => cost (x i)) := by
  let T := fun i => cost (x i)
  have b : Budget T := fun i => budget _
  have h (i) := (room (x i)).2.1
  have u : Fixed F (fun v : Cabinet F × Command F => (v.1,unplug v.2.1,v.2.2)) := by
    circuit
  have p := (u.paid (fun i => (x i,c i)) b).seq
    (forward_paid (x:=x) (b:=fun i => unplug (c i).1) (d:=fun i => (c i).2) b h)
  exact p.seq (backward_paid b h)

theorem paid_pulse (s : I → Flat F) :
    Paid F s (fun i => pulse (s i)) (fun i => cost (s i).1) := by
  have x := Paid.input (F:=F) (a:=s) (T:=fun i => cost (s i).1)
  have y := paid_read s
  have r := (x.fst.pair y).seq (paid_round _ _)
  exact r.pair ((x.fst.pair (y.pair x.snd)).seq (paid_advance _))

end NR15.Small.Screen
