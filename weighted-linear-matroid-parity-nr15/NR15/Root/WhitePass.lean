import NR15.Root.Each

/-! One pass marks every star that cannot be peeled as an all-white rank-one star. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Spine
open NR53 NR15.Run Finset RangeCheck Chain
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {a n b : ℕ} {i j : I} {S : Finset I}
  {U : Bool → Finset ℕ} {k : Bool → ℕ} {r : Bool → Index}
  {d : Many.Sides Bank} {x : Surface F} {δ : I → Finset I}
  {h : I → I} {o : Mem ℕ}

abbrev Plan (F : Type) := (Surface F × Mem ℕ) × Many.Sides Bank
abbrev Output := Many.Sides Bank × Mem Bool
abbrev Step (F : Type) := (Plan F × ℕ) × Output
def initial (v : Plan F) : Output := (v.2,fun _ => false)
def askOne (v : Step F) : Test F :=
  let j := (listAll v.1.1.1.1).2 v.1.2
  ((v.1.1.1.1,v.2.1),v.1.1.1.2 j,j)
def mark (w : Out) (p : Mem Bool) (i : ℕ) : Output :=
  (w.1,if w.2 then p else store p i true)
def change (v : Step F) (w : Out) := mark w v.2.2 (askOne v).2.1

def One : NR15.Run.Row (Step F) Output := fun v y t =>
  1 ≤ t ∧ ∃ w, Check (askOne v) w t ∧ y = change v w

def CheckAll : NR15.Run.Row (Plan F) Output :=
  Pass (fun v => (listAll v.1.1).1) initial One

theorem pay_all : Bill F (CheckAll (F:=F)) := by
  refine pay_pass (by circuit) (by circuit) ?_
  apply Bill.uniform
  intro J a b T g
  choose w p y using fun i => (g i).2
  have t : Budget T := fun i => (g i).1
  have v := ((show Fixed F (askOne (F:=F)) by circuit).paid a t).seq (pay_check.paid p)
  exact ((Paid.input.pair v).thenFixed
    (show Fixed F (fun z : Step F × Out => change z.1 z.2) by circuit) t).congr
      (fun i => (y i).symm)

def GoodThrough (K : Matrix I I F) (χ : I → Bool) (h : I → I) (e : I → ℕ)
    (l : Stack) (n : ℕ) (p : Mem Bool) := ∀ i, p (e i) = false ↔
  ∀ j, e j ∈ support (l.front n) → h j = i → Related K χ i j

theorem GoodThrough.step {v : Mem Bool} {l : Stack} {w : Out}
    (p : GoodThrough K χ h e l n v) (g : Function.Injective e) (z : e j = l.2 n)
    (q : w.2 = true ↔ Related K χ (h j) j) :
    GoodThrough K χ h e l (n+1) (mark w v (e (h j))).2 := by
  intro i
  have y := p i
  simp only [Stack.front_succ,mem_insert,← z,g.eq_iff,mark]
  split
  next a =>
    have := q.mp a
    grind
  next a =>
    by_cases m : i = h j
    · subst i
      rw [store_same]
      simp
      exact fun h => (a (q.mpr h)).elim
    rw [store_other _ _ (fun y => m (g y))]
    grind

theorem inspect (p : Prepared K L e χ U k x δ)
    (h₁ : ∀ i, o (e i) = e (h i)) (g : banks x U d r) (v : n ≤ (listAll x).1) :
    ∃ y : Output, ∃ f b, Sequence initial One ((x,o),d) n y (Engine.time (Chain.cap x) b)
      ∧ banks x U y.1 f ∧ GoodThrough K χ h e (listAll x) n y.2 ∧
      b + funds U k f ≤ n*each (Chain.cap x) + funds U k r := by
  induction n with
  | zero =>
    refine ⟨initial ((x,o),d),r,0,?_,g,?_,by simp⟩
    · rw [show Engine.time (Chain.cap x) 0 = 0 by simp [Engine.time]]
      exact .nil .. 
    simp [GoodThrough,initial,support,Stack.front]
  | succ n ih =>
    obtain ⟨u,f,b,t,s,w,c⟩ := ih (by omega)
    obtain ⟨j,_,z⟩ := mem_image.mp (p.all.get v)
    obtain ⟨y,f',b',t₁,s₁,w₁,c₁,v₁⟩ := checked p s (h j) j
    refine ⟨mark y u.2 (e (h j)),f',b+b',?_,s₁,w.step p.inj z w₁,?_⟩
    · have t₀ := Engine.time_pos (Chain.cap x) c₁
      rw [show Engine.time (Chain.cap x) (b+b') = Engine.time (Chain.cap x) b +
        Engine.time (Chain.cap x) b' by simp [Engine.time,Nat.mul_add]]
      refine t.append t₀ ⟨t₀,y,?_,?_⟩
      · simpa only [askOne,← z,h₁] using t₁
      simp only [change,askOne,← z,h₁]
    rw [Nat.succ_mul]; omega

end NR15.Root.DNS.Spine
