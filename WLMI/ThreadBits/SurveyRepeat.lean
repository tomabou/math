import WLMI.ThreadBits.SurveyTyped

/-! # Stopping early can only decrease the allowance -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
namespace WLMI.ThreadBits.Scanning
open Twin (tree Instruction Value Link Program)
open WLMI.Model
variable {K X X' Y Y' U U' Z Z' : Type} [Field K] [DecidableEq K] {C : Machine K}
  {n m b k t l j i : ℕ} {a d e : Twin.Tree} {I : Link X X'} {J : Link Y Y'}
  {p : Cmd K X Y} {q : Cmd K X' Y'}


theorem repeat_height {W : Link Z Z'} {w : K} {f : Y → (Y ⊕ Z) × ℕ}
    (step : ∀ m, b ≤ m → m+l ≤ k → ∀ y, Good C w m (J.repr y) →
      Good C w (m+l) ((Twin.sum J W).repr (f y).1)) (u : Y)
    (hu : Good C w b (J.repr u)) (h : b+n*l ≤ k) :
    Good C w (b+n*l) ((Twin.opt W).repr (loopRun f n u).1) := by
  induction n generalizing b u with
  | zero => rw [loopRun]; exact good_empty
  | succ n ih =>
    rw [Nat.succ_mul, Nat.add_comm (n*l), ← Nat.add_assoc] at h ⊢
    rw [loopRun]
    have g := step b le_rfl (by omega) u hu
    dsimp only [addCost]
    split
    · rename_i v he
      rw [he] at g
      exact ih (b:=b+l) (fun m e => step m (by omega)) v (good_left.mp g) (by omega)
    · rename_i v he
      rw [he] at g
      exact good_some.mpr ((good_right.mp g).mono (by omega))

theorem On.repeatUntil (L : Laws C) (R : RunsPair C) {W : Link Z Z'}
    {s : Cmd K (X × Y) (Y ⊕ Z)} {s' : Cmd K (X' × Y') (Y' ⊕ Z')}
    (hp : Program (shadow C) I J p q)
    (hs : Program (shadow C) (Twin.pair I J) (Twin.sum J W) s s')
    (u : On C I J p t) (v : On C (Twin.pair I J) (Twin.sum J W) s l) :
    On C I (Twin.opt W) (.repeatUntil n p s) (t+n*l) := by
  intro k b w hw hv hk x hx
  have h := u hw hv (by omega : b+t ≤ k) x hx
  have run := fun m (e : b ≤ m) (g : m+l ≤ k) (y : Y)
      (hy : Good C w m (J.repr y)) =>
    v hw (C.g.mono e hv) g (x,y) ((hx.mono e).pair hy)
  constructor
  · let inv := fun i (z : History.V) => ∃ m, b ≤ m ∧ m+i*l ≤ k ∧
      ∃ y : Y, z = (convert C J).repr y ∧ Good C w m (J.repr y)
    apply L.repeatUntil inv h.1
    · exact ⟨b+t,by omega,by omega,_,R.out hp x,h.2⟩
    intro i hi z hz
    obtain ⟨m,e,g,y,rfl,hy⟩ := hz
    rw [Nat.succ_mul] at g
    have a := run _ e (by omega) y hy
    refine ⟨a.1,?_⟩
    intro z hz
    have hh := R.out hs (x,y)
    rw [convert_sum] at hh
    have hm := a.2
    cases he : (s.run (x,y)).1 with
    | inl y' =>
      rw [he] at hh hm
      have hr : Sum.inl ((convert C J).repr y') = Sum.inl z :=
        (congrArg Twin.Value.out hh).symm.trans hz
      exact ⟨m+l,by omega,by omega,y',(Sum.inl.inj hr).symm,good_left.mp hm⟩
    | inr t =>
      rw [he] at hh
      have hr := (congrArg Twin.Value.out hh).symm.trans hz
      contradiction
  · rw [Cmd.run,← Nat.add_assoc]
    exact repeat_height (k:=k) (f:=fun y => s.run (x,y))
      (fun m e g y hy => (run m (by omega) g y hy).2) _ h.2 (by omega)

theorem Rated.repeatUntil (L : Laws C) (R : RunsPair C)
    (h : Rated C a t) (g : Rated C d l) : Rated C (.repeatUntil n a d) (t+n*l) := by
  intro X X' Y Y' I J p q hp he
  cases hp <;> simp only [Twin.tree,Twin.Tree.repeatUntil.injEq,reduceCtorEq] at he
  case repeatUntil ha hb =>
    obtain ⟨rfl,he⟩ := he
    exact On.repeatUntil L R ha hb (h ha he.1) (g hb he.2)

end WLMI.ThreadBits.Scanning
