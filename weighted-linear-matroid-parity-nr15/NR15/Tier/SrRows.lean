import NR15.Tier.SrTrials

/-! A bounded rectangular pass for all the changing trial rows,
and a combined direct step on the displayed data. -/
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
open NR53.Repair NR53.Repair.Actual
variable {c d : Command F} {u : Mem F} {x : Fin n → F} {k : ℕ}

section
variable {X : Type} {v : X → Cabinet F} {r : X → Command F}
  {h : X → Mem F} {i : X → ℕ}

theorem fixed_move (v₀ : Fixed F v) (r₀ : Fixed F r) (h₀ : Fixed F h) (i₀ : Fixed F i) :
    Fixed F (fun p => rowMove (v p) (r p) (h p) (i p)) := by
  have p := fixed_offset v₀ r₀ (.bit true) (i₀.inc (.num 1))
  have t {j : X → ℕ} (j₀ : Fixed F j) :
      Fixed F (fun x => rowStep (offsets (v x) (r x) false) (h x) (j x)) := by
    have d := fixed_offset v₀ r₀ (.bit false) (j₀.inc (.num 1))
    exact (h₀.get j₀).add (d.snd.mul (h₀.get (d.fst.dec (.num 1))))
  exact (t i₀).add (p.snd.mul (t (p.fst.dec (.num 1))))

end

abbrev Slate (F : Type) := ℕ × Grid F
abbrev Bundle (F : Type) := Flat F × Slate F

def fee (s : Bundle F) :=
  cost s.1.1 + ((s.2.1:ℝ)+1)*((cols s.1.1:ℝ)+1)

def rowPass (s : Bundle F) (c : Command F) := sample s.1.1 c s.2.1 s.2.2

def update (s : Bundle F) : Bundle F :=
  (pulse s.1,s.2.1,rowPass s (read s.1))

theorem cost_le (s : Bundle F) : cost s.1.1 ≤ fee s :=
  le_add_of_nonneg_right (by positivity)

theorem fee_pos (s : Bundle F) : 1 ≤ fee s := (budget _).trans (cost_le _)

theorem rows_le (s : Bundle F) :
    (s.2.1:ℝ) ≤ fee s ∧ (cols s.1.1:ℝ) ≤ fee s ∧ (s.2.1:ℝ)*cols s.1.1 ≤ fee s := by
  have q : ((s.2.1:ℝ)+1)*((cols s.1.1:ℝ)+1) ≤ fee s :=
    le_add_of_nonneg_left (zero_le_one.trans (budget _))
  refine ⟨le_trans ?_ q,(room _).2.1.trans (cost_le _),le_trans ?_ q⟩
  · exact (le_add_of_nonneg_right zero_le_one).trans
      (le_mul_of_one_le_right (by positivity) (by simp))
  exact mul_le_mul (by simp) (by simp) (by positivity) (by positivity)

theorem paid_pass (s : I → Bundle F) (c : I → Command F) :
    Paid F (fun i => (s i,c i)) (fun i => rowPass (s i) (c i)) (fun i => fee (s i)) := by
  have a := Fixed.var (F:=F) (X:=Bundle F × Command F)
  have b := Fixed.var (F:=F) (X:=((Bundle F × Command F) × ℕ) × ℕ)
  have u := b.fst.fst
  have n := a.fst.fst.fst.fst.fst.fst.fst.fst.fst
  exact a.fst.snd.fst.payRect n (fixed_move u.fst.fst.fst u.snd
    (u.fst.snd.snd.get b.fst.snd) b.snd) _ (fun _ => fee_pos _) (fun _ => rows_le _)

theorem paid_update (s : I → Bundle F) :
    Paid F s (fun i => update (s i)) (fun i => fee (s i)) := by
  have x := Paid.input (F:=F) (a:=s) (T:=fun i => fee (s i))
  have y := x.fst.seq ((paid_read _).mono (fun i => cost_le (s i)))
  have r := x.fst.seq ((paid_pulse _).mono (fun i => cost_le (s i)))
  exact r.pair (x.snd.fst.pair ((x.pair y).seq (paid_pass _ _)))

end NR15.Small.Screen
