import NR15.Root.Fit

/-! A single numerical trial handles both degree cases. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Chain
open NR53 NR15.Run Finset RangeCheck Many
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {a n b : ℕ} {i j : I} {S : Finset I}
  {U : Bool → Finset ℕ} {k : Bool → ℕ} {r : Bool → Index}
  {d : Sides Bank}

  {x : Surface F} {δ : I → Finset I}

def decidePick (x : Surface F) (y : Reported) (v : Layers.Pick) :=
  (y.1,if World.accept y.2 (listAll x).1 then Layers.component y.2 else v)

abbrev Choice := Sides Bank × Layers.Pick
def Attempt : Row (TrialInput F) Choice := fun z y t =>
  1 ≤ t ∧ ∃ w b, DenseRun z w b ∧ b ≤ t ∧
    ∃ u c, Pack z.1 u c ∧ c ≤ t ∧
    ∃ v d, Layers.Solve u v d ∧ d ≤ t ∧ y = decidePick z.1.1 w v

theorem pay_attempt : Bill F (Attempt (F:=F)) := by
  apply Bill.uniform
  intro J a b T h
  have p := Paid.input (F:=F) (a:=a) (T:=T)
  have t : Budget T := fun i => (h i).1
  choose w g v q u c l k y d r z m using fun i => (h i).2
  have j := (pay_dense.paid (a:=a) v).mono q
  have l₁ := p.fst.seq ((pay_pack.paid (a:=fun i => (a i).1) l).mono k)
  have l₂ := l₁.seq ((Layers.pay_solve.paid r).mono z)
  let f := fun z : Surface F × Reported × Layers.Pick => decidePick z.1 z.2.1 z.2.2
  exact ((p.fst.fst.pair (j.pair l₂)).thenFixed
    (show Fixed F f by unfold f; circuit) t).congr fun i => (m i).symm

def voucher (n m : ℕ) := (48+4*ticks n)*(m+1)
def creditExtra (n l d : ℕ) := 1+3*l+2+4*d*voucher n 0+voucher n d
def chargeTrial (n m : ℕ) := 2048*(ticks n+1)*(m+1)

theorem creditExtra.pay (n l d : ℕ) :
    1+3*(l:ℝ) ≤ Engine.time n (creditExtra n l d) ∧
    Layers.price n d ≤ Engine.time n (creditExtra n l d) := by
  constructor
  · unfold Engine.time
    exact_mod_cast (show 1+3*l ≤ ticks n * creditExtra n l d from
      (show 1+3*l ≤ creditExtra n l d by unfold creditExtra; omega).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  rw [Layers.price,Layers.full]
  have h := show (1:ℝ) ≤ ticks n by exact_mod_cast Nat.succ_pos _
  change 1+4*(d:ℝ)*(↑(ticks n * voucher n 0))+1+↑(ticks n * voucher n d) ≤
    ↑(ticks n * creditExtra n l d)
  unfold creditExtra
  push_cast
  nlinarith [Nat.cast_nonneg (α:=ℝ) l]

theorem creditExtra.fits {n m l d : ℕ} (a : l ≤ m) (b : d ≤ 3*m) :
    2*budget n m + creditExtra n l d ≤ chargeTrial n m := by
  have z (t : ℕ) : 2*(32*(t+1)*(m+1)) +
      (1+3*l+2+4*d*((48+4*t)*(0+1))+(48+4*t)*(d+1)) ≤ 2048*(t+1)*(m+1) := by
    nlinarith [Nat.mul_le_mul_left t b,Nat.zero_le (t*m)]
  exact z _

def Covers (K : Matrix I I F) (L : I → H) (χ : I → Bool) (x : Surface F) (a : ℕ) :=
  ∀ S, Proper L K S → a < mass (weight x χ) S

theorem Prepared.attempt [Nonempty I] (p : Prepared K L e χ U k x δ)
    (s : ∀ i j, K i j = -K j i) (g : Layers.Symmetric δ)
    (h : banks x U d r) (a : ℕ) :
    ∃ (z : Choice), ∃ q c, banks x U z.1 q ∧
      Attempt ((x,a),d) z (Engine.time (cap x) c) ∧
      (Layers.Found L K e z.2 ∨ (z.2.1 = false ∧ Covers K L χ x a)) ∧
      0 < c ∧ c + funds U k q ≤ chargeTrial (cap x) (total x χ a) + funds U k r := by
  obtain ⟨y,q,f,c,b,v,u,w,j,m⟩ := p.run a h
  obtain ⟨A,t,n,l,d₁⟩ := p.trim a s
  obtain ⟨t₁,t₂⟩ := p.sizes a A
  obtain ⟨z,u₁,q₁⟩ := (p.low_ready s g t).solve l n t₁
  let D := Layers.units (stencil x) (allowance x a) e A
  let B := creditExtra (cap x) (listAll x).1 D
  obtain ⟨c₁,c₂⟩ := creditExtra.pay (cap x) (listAll x).1 D
  have h₂ := Engine.time_mono (cap x) (Nat.le_add_left B c)
  have h₃ := Engine.time_mono (cap x) (Nat.le_add_right c B)
  refine ⟨decidePick x y z,q,c+B,b,
    ⟨Engine.time_pos _ (by omega),_,_,v,h₃,_,_,p.pack a,c₁.trans h₂,_,_,u₁,c₂.trans h₂,rfl⟩,
    ?_,by omega,?_⟩
  · simp only [decidePick]
    rw [p.all.2]
    unfold World.Verdict at w
    split at w
    next k =>
      rw [ite_eq_left k]
      exact Or.inl (Layers.Found.component w u.forest)
    next k =>
      rw [ite_eq_right k]
      rcases q₁ with a|⟨q',u'⟩
      · exact .inl a
      refine .inr ⟨q',?_⟩
      intro S v'
      by_contra! b
      apply d₁ u' S _ v'
      intro i e'
      refine mem_filter.mpr ⟨mem_univ _,le_of_not_gt fun y => ?_⟩
      exact w S ⟨v',b,v'.2.2.2,i,e',y⟩
  have g₁ : (listAll x).1 ≤ total x χ a := Nat.le_add_right _ _
  have y₁ : 2*budget (cap x) (total x χ a)+B ≤ chargeTrial (cap x) (total x χ a) :=
    creditExtra.fits g₁ t₂
  omega

end NR15.Root.DNS.Chain
