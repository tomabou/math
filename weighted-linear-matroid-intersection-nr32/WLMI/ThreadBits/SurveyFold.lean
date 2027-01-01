import WLMI.ThreadBits.SurveyTyped

/-! # A field-data bound through every carry and every seed insertion -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
namespace WLMI.ThreadBits.Scanning
open Twin (tree Instruction Value Link Program)
open WLMI.Model
variable {K X X' Y Y' U U' Z Z' : Type} [Field K] [DecidableEq K] {C : Machine K}
  {n m b k t l j i : ℕ} {a d e : Twin.Tree} {I : Link X X'} {J : Link Y Y'}
  {p : Cmd K X Y} {q : Cmd K X' Y'}


theorem fold_height {w : K} {f : Fin n → Y → Y × ℕ}
    (step : ∀ m, b ≤ m → m+l ≤ k → ∀ i y, Good C w m (J.repr y) →
      Good C w (m+l) (J.repr (f i y).1)) (u : Y × ℕ)
    (hu : Good C w b (J.repr u.1)) (xs : List (Fin n)) (h : b+xs.length*l ≤ k) :
    Good C w (b+xs.length*l) (J.repr (foldRun f u xs).1) := by
  induction xs with
  | nil => simpa [foldRun]
  | cons i xs ih =>
    rw [List.length_cons,Nat.succ_mul,← Nat.add_assoc] at h ⊢
    exact step _ (Nat.le_add_right b _) h i _ (ih (by omega))

theorem On.fold (L : Laws C) (R : RunsPair C)
    {s : Cmd K (X × Fin n × Y) Y} {s' : Cmd K (X' × Fin n × Y') Y'}
    (hp : Program (shadow C) I J p q)
    (hs : Program (shadow C) (Twin.pair I (Twin.pair Twin.same J)) J s s')
    (u : On C I J p t) (v : On C (Twin.pair I (Twin.pair Twin.same J)) J s l) :
    On C I J (.fold n p s) (t+n*l) := by
  intro k b w hw hv hk x hx
  have h := u hw hv (by omega : b+t ≤ k) x hx
  have run := fun m (e : b ≤ m) (g : m+l ≤ k) (i : Fin n) (y : Y)
      (hy : Good C w m (J.repr y)) =>
    v hw (C.g.mono e hv) g (x,i,y) ((hx.mono e).pair (good_nat.pair hy))
  constructor
  · let inv := fun i (z : History.V) => ∃ m, b ≤ m ∧ m+i*l ≤ k ∧
      ∃ y : Y, z = (convert C J).repr y ∧ Good C w m (J.repr y)
    apply L.fold inv h.1
    · exact ⟨b+t,by omega,by omega,_,R.out hp x,h.2⟩
    intro i hi z hz
    obtain ⟨m,e,g,y,rfl,hy⟩ := hz
    rw [Nat.succ_mul] at g
    have a := run _ e (by omega) ⟨i,hi⟩ y hy
    exact ⟨a.1,m+l,by omega,by omega,_,R.out hs (x,⟨i,hi⟩,y),a.2⟩

  · rw [Cmd.run,← Nat.add_assoc]
    have ans := fold_height (k:=k) (f:=fun i y => s.run (x,i,y))
      (fun m e g i y hy => (run m (by omega) g i y hy).2) (p.run x) h.2 (List.finRange n)
      (by rw [List.length_finRange]; omega)
    rw [List.length_finRange] at ans
    exact ans

theorem Rated.fold (L : Laws C) (R : RunsPair C)
    (h : Rated C a t) (g : Rated C d l) : Rated C (.fold n a d) (t+n*l) := by
  intro X X' Y Y' I J p q hp he
  cases hp <;> simp only [Twin.tree,Twin.Tree.fold.injEq,reduceCtorEq] at he
  case fold ha hb =>
    obtain ⟨rfl,he⟩ := he
    exact On.fold L R ha hb (h ha he.1) (g hb he.2)

end WLMI.ThreadBits.Scanning
