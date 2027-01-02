import NR53.UncutBasis
import NR53.StackWalk

/-! One physical walk transports the source and *every* bid
against it, without installing the bids in the machine state. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Skew NR53.Front Matrix Finset Classical
open NR53.Wedge NR53.Skew.Hubs
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}
  {root : Fin n → Fin n} {A : Matrix (Fin n) (Fin n) F} {u v : Fin n → Fin n → F}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {x y : Cabinet F}

def read (u : Fin n → Fin n → F) (c : Fin n → F) (i : Fin n) := c ⬝ᵥ u i
def move (w : Look R x P) (c : Fin n → F) := w.peel.ray (w.guide.pullRow c)

theorem lift_move (w : Look R x P) (m : View A root (piles n x) (home R) D.B u) :
    ∃ v, View A root (piles n (hopBack x)) (home w.peel.hubs) w.peel.family.B v ∧
      ∀ c, read v (move w c) = read u c := by
  have q : View A root w.stored (home w.parts) (w.guide.outside D.B) (w.guide.forward ∘ u) :=
    Recording.step w.guide D.form x.1.1.1.1 w.state.root.data.mat m
  obtain ⟨v,h,a⟩ := Released.full_view w.peel q (w.guide.clean D.form D.c)
  rw [StepView.newpile w]
  refine ⟨v,h,fun c => ?_⟩
  funext i
  have j : w.guide.pullRow c ⬝ᵥ w.peel.L (v i) = move w c ⬝ᵥ v i :=
    LinearMap.congr_fun (w.peel.split.dual (w.guide.pullRow c)) _
  have b : w.guide.forward (u i) = w.peel.L (v i) := a i
  rw [← b] at j
  exact j.symm.trans (LinearMap.congr_fun (w.guide.dual c) (u i))

structure Arrival (A : Matrix (Fin n) (Fin n) F) (root : Fin n → Fin n) (y : Cabinet F) where
  U : Type
  H : Type
  [fu : Fintype U]
  [fh : Fintype H]
  D : Family F (Fin n) U
  R : Hubs D H
  P : H → FamilyOut F (Fin n)
  u : Fin n → Fin n → F
  view : View A root (piles n y) (home R) D.B u
  stack : Stacked R y P
  endTime : leftTime y = 0

attribute [instance] Arrival.fu Arrival.fh

theorem transported (w : Walk R x P y) (m : View A root (piles n x) (home R) D.B u) :
    ∃ b : Arrival A root y, read b.u b.D.c = read u D.c ∧
      ∀ c a, quote x.1.1 c a → ∃ d r, read b.u d = read u c ∧ quote y.1.1 d r ∧
        fees b.R b.P d = fees R P c ∧ Jump (fees R P c) (leftTime x) a r := by
  induction w generalizing u with
  | stop s l =>
    refine ⟨⟨_,_,_,_,_,_,m,s,l⟩,rfl,?_⟩
    intro c a e
    refine ⟨c,a,rfl,e,rfl,le_rfl,?_,Or.inl (by simp [l])⟩
    rintro b ⟨_,_,_,t,q⟩
    exact (s.root.tariff.test e (t.bound (fun i _ => (s.saved.shape paint_odd).real i)).1).1 q
  | @step U H _ D R x y P k _ ih =>
    obtain ⟨v,h,q⟩ := lift_move k m
    obtain ⟨b,e,l⟩ := ih h
    refine ⟨b,e.trans (q D.c),?_⟩
    intro c a s
    obtain ⟨d,r,j⟩ := k.quote_at s
    obtain ⟨f,t,w,z,same,g⟩ := l _ d r
    rw [k.equal_fees,Look.spent] at g
    refine ⟨f,t,w.trans (q c),z,same.trans (k.equal_fees c),?_⟩
    have v := j.add g
    rwa [Nat.add_sub_of_le k.le] at v

end NR15.Tier.Study
