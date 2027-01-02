import NR15.Tier.SrOffsets

/-! Scalar code for one panel write. Both offsets can be computed
using only entries of the displayed command and the saved stack. -/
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

section
variable {X : Type} {x : X → Cabinet F} {r : X → Command F}
  {h : X → Grid F} {b : X → Bool} {i j : X → ℕ}

theorem fixed_config (u : Fixed F r) :
    Fixed F (fun p => config (r p)) :=
  u.fst.pair ((Fixed.num 0).pair ((Fixed.num 0).pair (.num 0)))

theorem fixed_weight (v : Fixed F x) (u : Fixed F r) (t : Fixed F b) (a : Fixed F i) :
    Fixed F (fun p => weight (x p) (r p) (b p) (i p)) :=
  t.branch (fixed_releasedCoeff (fixed_config u) v.snd u.snd a)
    ((Fixed.lit 0).sub (factor_cost u.fst a))

theorem fixed_offset (v : Fixed F x) (u : Fixed F r) (t : Fixed F b) (a : Fixed F i) :
    Fixed F (fun p => offsets (x p) (r p) (b p) (i p)) := by
  have e := fixed_stageKey (fixed_config u) (a.dec (.num 1))
  have g := fixed_weight v u t (a.dec (.num 1))
  exact Fixed.by_test (a.eq (.num 0)) ((Fixed.num 0).pair (.lit 0))
    ((Fixed.by_test g.isZero a (e.inc (.num 1))).pair g)

theorem pixel (v : Fixed F x) (u : Fixed F r) (t : Fixed F b)
    (m : Fixed F h) (a : Fixed F i) (d : Fixed F j) :
    Fixed F (fun p => Held.after (h p) (offsets (x p) (r p) (b p))
      (offsets (x p) (r p) (b p)) (i p) (j p)) := by
  have f := fixed_offset v u t a
  have g := fixed_offset v u t d
  simp only [Held.after_at]
  exact ((((m.get a).get d).add (f.snd.mul ((m.get f.fst).get d))).add
    (g.snd.mul ((m.get a).get g.fst))).add ((f.snd.mul g.snd).mul ((m.get f.fst).get g.fst))

end

def cost (z : Cabinet F) := ((rows z:ℝ)+1)*((cols z:ℝ)+1)

theorem budget (z : Cabinet F) : 1 ≤ cost z := by
  unfold cost
  exact one_le_mul_of_one_le_of_one_le (by simp) (by simp)

theorem limits (z : Cabinet F) :
    ((rows z+1:ℕ):ℝ) ≤ cost z ∧ ((cols z+1:ℕ):ℝ) ≤ cost z ∧
      ((rows z+1:ℕ):ℝ)*(↑(cols z+1:ℕ)) ≤ cost z := by
  unfold cost
  push_cast
  exact ⟨le_mul_of_one_le_right (by positivity) (by simp),
    le_mul_of_one_le_left (by positivity) (by simp),le_rfl⟩

abbrev Write (F : Type) := Cabinet F × Command F × Grid F

theorem paid_refresh (v : I → Write F) (b : Bool) :
    Paid F v (fun i => refresh (v i).1 (v i).2.1 (v i).2.2 b)
      (fun i => cost (v i).1) := by
  have x := Fixed.var (F:=F) (X:=Write F)
  have y := Fixed.var (F:=F) (X:=(Write F × ℕ) × ℕ)
  have k := x.fst.fst.fst.fst.fst.fst
  have p := y.fst.fst
  exact (k.snd.inc (.num 1)).payRect (k.fst.inc (.num 1))
    (pixel p.fst p.snd.fst (.bit b) p.snd.snd y.fst.snd y.snd) v
    (fun _ => budget _) (fun _ => limits _)

theorem paid_advance (v : I → Write F) :
    Paid F v (fun i => advance (v i).1 (v i).2.1 (v i).2.2)
      (fun i => cost (v i).1) := by
  have x := Paid.input (F:=F) (a:=v) (T:=fun i => cost (v i).1)
  exact (x.fst.pair (x.snd.fst.pair (paid_refresh _ false))).seq (paid_refresh _ true)

end NR15.Small.Screen
