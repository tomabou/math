import NR53.InitLabPeriodExitAware
import NR53.InitLabPeriodBroadSpace
import NR53.TieLabFeedHandoff
import NR53.SparsePressResumed
import NR53.StackRunVisible
import NR53.Charge

/-! Charge only the real rectangular loops of the root reset. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Front Phys Wedge Refill
open scoped Classical
namespace Bound
namespace ExitFile
open Restart Ordinary Front Phys.Bands Skew Skew.Hubs
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Refill.File F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l : Ordinary.Answer} {v : Addr}
variable {c : Mem F} {y : Package F} {M : Grid F}
variable {T cap : ℕ} {γ : Fin n → Bool}
open Substitute.Pool Phase
variable {a : Settings} {A₁ : Mat F a.1.1 a.1.2} {w₁ : Fin a.1.2 → ℤ}
  {L₁ : Prices a.1.1 h} {J₁ : Selection a.1.2} {S₁ : Selection a.1.1}
  {τ₁ : Reprice.Task (Ordinary.Name a.1.2 S₁) n} {N : ℕ}
variable {ι : Type*} {B₀ : ι → ℝ} {K₀ : ι → ℕ} {δ : ℝ}

theorem paid_clean (v : ι → Package F) (h : Budget B₀)
    (e₀ : ∀ i, ((v i).1.rows:ℝ) ≤ B₀ i ∧ ((v i).1.width:ℝ) ≤ B₀ i ∧
      ((v i).1.rows:ℝ)*(v i).1.width ≤ B₀ i) :
    Paid F v (fun i => Restart.clean (v i)) B₀ := by
  have z := Fixed.var (F:=F) (X:=Package F)
  have t := z.fst.fst.fst
  have n := t.snd.fst.fst.fst
  have a := Fixed.var (F:=F) (X:=(Package F × ℕ) × ℕ)
  have c := a.fst.fst.snd.snd
  have i := a.fst.snd
  have j := a.snd
  have b := a.fst.fst.fst.fst
  have w := b.fst.snd.fst
  have g := ((w.fst.snd.snd.get i).get j)
  have g' := ((b.snd.get b.fst.snd.snd.fst).get i).get j
  have u := (c.get i).isZero
  have r := (c.get j).isZero
  have f := u.by_test (r.by_test g (.lit 0)) (.lit 0)
  have f' := u.by_test (r.by_test g' (.lit 0)) (.lit 0)
  have m := t.fst.payRect n f v h e₀
  have m' := t.fst.payRect n f' v h e₀
  have y := Fixed.var (F:=F) (X:=Package F × ℕ)
  have e := (y.fst.snd.snd.get y.snd).isZero.by_test (y.fst.fst.fst.fst.snd.fst.snd.get y.snd) (.int 0)
  have p := n.payTab (.int 0) e v h (fun i => (e₀ i).2.1)
  have table := (n.paid v h).pair ((t.snd.fst.fst.snd.fst.paid v h).pair m)
  have file := (t.fst.paid v h).pair ((table.pair p).pair (t.snd.snd.paid v h))
  have write := ((z.fst.fst.snd.pair t.snd.snd.fst).paid v h).pair m'
  have aux := Fixed.var (F:=F) (X:=(Mem (Grid F) × ℕ) × Grid F)
  have x := write.seq ((aux.fst.fst.put aux.fst.snd aux.snd).paid _ h)
  exact ((file.pair x).pair (z.fst.snd.paid v h)).pair (z.snd.paid v h)

/-! Return the ordinary surface with all historical piles accessible through the range directory. -/
abbrev Source (F : Type) := Settings × Answer × Restart.Package F × Fast.Ranges

def seen (u : Source F) : Fast.Input F := ((Restart.clean u.2.2.1).1,u.2.2.2)
def restored (u : Source F) : Settings × Answer × Branched.Surface F :=
  (u.1,u.2.1,(state u.1.1.2 u.2.1 u.2.2.1).2.1)

structure Funded (u : Source F) (b : ℝ) (k : ℕ) : Prop where
  file : Fast.Good u.2.2.1.1 u.2.2.2
  one : 1 ≤ b
  size : (u.2.2.1.1.rows:ℝ) ≤ b ∧ (u.2.2.1.1.width:ℝ) ≤ b ∧
    (u.2.2.1.1.rows:ℝ)*u.2.2.1.1.width ≤ b
  time : Fast.timing (seen u) ≤ b
  read : logFactor u.2.2.2.1.1 ≤ k

set_option maxHeartbeats 1000000 in
theorem surface (a : ι → Source F) (g : ∀ i, Funded (a i) (B₀ i) (K₀ i)) :
    Paced F a (restored ∘ a) B₀ K₀ := by
  have b : Budget B₀ := fun i => (g i).one
  have t := Paid.input (F:=F) (a:=a) (T:=B₀)
  have y := t.snd.snd.fst.seq (paid_clean _ b (fun i => (g i).size))
  have x : Paid F a (seen ∘ a) B₀ := y.fst.pair t.snd.snd.snd
  have d (i) : Fast.Good (seen (a i)).1 (seen (a i)).2 := by
    have g₀ := (g i).file
    exact ⟨g₀.partition,g₀.inside,g₀.live,g₀.hit⟩
  have w := x.seq ((Fast.paid_cache _).mono (fun i => (g i).time))
  have v : Paid F a (fun i => ((seen (a i)).1.heads,(seen (a i)).1.fees)) B₀ := (w.seq (Fast.paid_headers _ b (fun i => (g i).size.2.1))).congr
    (fun i => Prod.ext (d i).heads_eq (d i).fees_eq)
  have f := y.thenFixed fix_boardTail b
  have m := f.fst.pair (v.fst.pair (f.snd.pair y.snd.snd))
  have j := ((m.pair v.snd).pair y.snd.fst.snd.snd).paced K₀
  have o := (y.fst.fst.fst.snd.fst.pair y.snd.fst).paced K₀
  have r := (w.paced K₀).seq (((Fast.Frozen.build_towers (seen ∘ a) d).mono
    (fun i => (g i).time)).cap (fun i => (g i).read))
  exact (t.fst.paced K₀).pair ((t.snd.fst.paced K₀).pair ((j.pair r).pair o))

/-! Each range requires one pass over the surviving axes. Uncompressed records contribute additively. -/
def work (u N : ℕ) : ℝ := ((u^12:ℕ):ℝ)*N*logFactor N
def factor (c : ℕ) : ℕ := 200 + (c+1)*2

structure Raw (z : Source F) (c N : ℕ) : Prop where
  good : Fast.Good z.2.2.1.1 z.2.2.2
  pos : 1 ≤ z.1.2.1.1
  scale : z.1.2.1.1^12 ≤ N
  rows : z.2.2.1.1.rows ≤ z.1.2.1.1^12
  width : z.2.2.1.1.width ≤ N
  count : z.2.2.1.1.count ≤ 200*N*logFactor N
  slots : z.2.2.2.1.1 ≤ c*z.1.2.1.1^12

theorem Raw.funded {z : Source F} {k : ℕ} (a₀ : Raw z k N) :
    Funded z ((factor k:ℝ)*work z.1.2.1.1 N) ((k+1)*logFactor N) := by
  let u := z.1.2.1.1^12
  let t := u*N*logFactor N
  have e : 1 ≤ u := Nat.one_le_pow _ _ a₀.pos
  have g : 1 ≤ N := e.trans a₀.scale
  have b : u*N ≤ t := Nat.le_mul_of_pos_right _ (logFactor_pos _)
  have c : N ≤ t := (Nat.le_mul_of_pos_left _ e).trans b
  have l : t ≤ factor k*t := Nat.le_mul_of_pos_left _ (by unfold factor; omega)
  have q : (factor k:ℝ)*work z.1.2.1.1 N = ((factor k*t:ℕ):ℝ) := by
    simp only [work,t,u,Nat.cast_mul]
  rw [q]
  refine ⟨a₀.good, Nat.one_le_cast.mpr ((g.trans c).trans l),?_,?_,
    logFactor_scale (a₀.slots.trans (Nat.mul_le_mul_left _ a₀.scale))⟩
  · exact ⟨Nat.cast_le.mpr (((a₀.rows.trans a₀.scale).trans c).trans l),
      Nat.cast_le.mpr ((a₀.width.trans c).trans l),
      by rw [← Nat.cast_mul];exact Nat.cast_le.mpr (((Nat.mul_le_mul a₀.rows a₀.width).trans b).trans l)⟩
  have i : z.2.2.2.1.1+1 ≤ (k+1)*u := by
    rw [add_mul,one_mul]
    exact Nat.add_le_add a₀.slots e
  have j : z.2.2.1.1.width+1 ≤ 2*N := by have := a₀.width;omega
  have r : z.2.2.1.1.count ≤ 200*t := a₀.count.trans (by
    rw [mul_assoc,show t = u * (N*logFactor N) from Nat.mul_assoc ..]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ e))
  have w : (k+1)*u*(2*N) ≤ (k+1)*2*t := by
    rw [show (k+1)*u*(2*N) = (k+1)*2*(u*N) by ring]
    exact Nat.mul_le_mul_left _ b
  have h : z.2.2.1.1.count+(z.2.2.2.1.1+1)*(z.2.2.1.1.width+1) ≤ factor k*t := by
    rw [factor,add_mul 200]
    exact Nat.add_le_add r ((Nat.mul_le_mul i j).trans w)
  change (z.2.2.1.1.count:ℝ)+((z.2.2.2.1.1:ℝ)+1)*((z.2.2.1.1.width:ℝ)+1) ≤ _
  exact_mod_cast h

/-! Close the range directory and pass the full ordinary state to the middle stage. -/
theorem program (a : ι → Source F) (N₀ : ι → ℕ) (k : ℕ) (g : ∀ i, Raw (a i) k (N₀ i)) :
    Paced F a (restored ∘ a) (fun i => work (a i).1.2.1.1 (N₀ i))
      (fun i => logFactor (N₀ i)) := by
  obtain ⟨p,C,D,z⟩ := surface a (fun i => (g i).funded)
  refine ⟨p,C*factor k,D*(k+1),fun i q K e t => ?_⟩
  rw [mul_assoc] at t
  rw [Nat.cast_mul,mul_assoc]
  exact z i q K e t

end ExitFile
end Bound

end NR53.Branched.Rescan.Period
