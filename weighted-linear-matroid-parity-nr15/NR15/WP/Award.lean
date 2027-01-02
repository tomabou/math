import NR15.WP.Short

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


open Run.Flow Atlas
variable {B : ℕ} {chan : Channel F Z} {conf : Source.Params} {z z' : Z}
  {p q o : Atlas R V A} {root : ℕ} {r₀ r₁ : Reply F} {L W : List (Action F)}
  {act₀ : Action F} {x₁ x₂ : Head F} {pair : Duo F}
variable {T : Caps} {C : Cut V R A}

theorem Award.relate (h : Award R V A s χ T k a b) (g : DP.Open R V A)
    (u : C.Tag a) (v : C.Tag c) (w : Present R a)
    (e : ∀ j ∈ R, j ∉ C.part → b j = d j) :
    Award R V A s χ T k c d := by
  intro P t j hj s₀ z
  obtain ⟨D,l⟩ := chain_ex g.dag C.rows C.sub a
  have y := v.mend g.dag g.live t u w e l
  apply h y _ hj s₀
  intro r
  have ex := (t.switch g v y u fun m hm n => (e m hm n).symm).1
  exact z (r.switch y.ok y.sub u ex.symm v e)

theorem Award.restore (h : Award R V A s χ T k a b) (g : DP.Open R V A)
    (u : Present R a) (v : Miss R V A a c) : Award R V A s χ T k c b :=
  let ⟨_,w,r⟩ := v; h.relate g w r u fun _ _ _ => rfl

theorem Award.mate (h : Award R V A s χ T k a b)
    (w : Best R (Pair V A a b) P) (l : Heads V s)
    (m : j ∈ leaders V s) (v : Short R (A j) k) (u : Miss R V A a (A j)) :
    j ∈ T (χ j) :=
  h w j m v (fun t => u.sleep (l.leaders_iff.mp m).1 w.ok w.sub t)

theorem Short.minimum (v : Short R a k) (l : Present R a) (t : C.Tag a)
    (w : i ∈ C.part) (m : ∀ j ∈ C.part, i ≤ j) (g : DP.Open R V A) :
    Short R (A i) k := by
  by_cases z : i ≤ k
  · exact (short_old g (C.sub w)).up z
  obtain ⟨b,hb,r⟩ := l
  have nb : b ∉ C.part := fun u => z ((m _ u).trans (v.index hb r).le)
  intro j hj f
  by_cases u : i ≤ j
  · exact g.dag _ (C.sub w) _ hj u
  exact (mul_eq_zero.mp
    ((t.determinant (C.member w) hb nb hj (fun h => u (m _ h))).trans
      (by simp [v j hj f]))).resolve_left r

def Funds (p : Atlas R V A) (s : ℕ → ℕ) (χ : ℕ → Bool) (T : Caps) :=
  ∀ i ∈ leaders V s, ∀ j ∈ V, p.key i = p.key j → j < i → i ∈ T (χ i)

def Full (p : Atlas R V A) (s : ℕ → ℕ) (χ : ℕ → Bool) (T : Caps) (i : ℕ) :=
  ∀ j ∈ leaders V s, p.key j = p.key i → j ∈ T (χ j)

theorem Award.full (h : Award R V A s χ T k a b)
    (g : DP.Open R V A) (l : Heads V s) (f : Funds p s χ T)
    (w : Best R (Pair V A a b) P) (z : Short R a k) (t : p.Agrees i a) :
    Full p s χ T i := by
  intro j hj e
  have v := l.leaders_iff.mp hj
  by_cases u : ∀ b ∈ (p.group i).part, j ≤ b
  · exact h.mate w l hj (z.minimum w.live t (Atlas.mem_iff.mpr ⟨v.1,e⟩) u g)
      (t.miss ((p.agrees v.1).as e))
  push Not at u
  obtain ⟨b,y,r⟩ := u
  obtain ⟨b₁,b₂⟩ := Atlas.mem_iff.mp y
  exact f j hj _ b₁ (e.trans b₂.symm) r

end NR15.WP
