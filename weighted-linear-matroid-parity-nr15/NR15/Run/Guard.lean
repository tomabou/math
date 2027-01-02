import NR15.Run.Bill

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Run
open NR53
variable {F X Y Z : Type} [Field F] [DecidableEq F] {I : Type*}
  {x x' : X} {y : Y} {z : Z} {c d b t : ℝ} {k n : ℕ}


variable {p : Row X X} {test : X → Bool} {y z : X}

def Stopped (p : Row X X) (test : X → Bool) : Row (X × ℕ) X :=
  fun w y t => ∃ k b, Walk p w.1 y b k ∧ k ≤ w.2 ∧ test y = false ∧ b+1 ≤ t

theorem Bill.stop (u : Bill F p) (e : Fixed F test)
    (on : ∀ {x y t}, p x y t → test x = true ∧ 1 ≤ t) :
    Bill F (Stopped p test) := by
  obtain ⟨step,C,m⟩ := u
  obtain ⟨K,f,h⟩ := e
  let M := C+K+8
  let code := Guard.code f step
  have l (x : X) : ((f.run x).2:ℝ) ≤ K := by exact_mod_cast (h x).2
  suffices ∀ {x y : X} {t : ℝ} {k n : ℕ}, Walk p x y t k → k ≤ n → test y = false →
      (code.run (x,n)).1 = y ∧ ((code.run (x,n)).2 : ℝ) ≤ M*(t+1) by
    refine ⟨code,M,?_⟩
    rintro ⟨x,n⟩ y t ⟨k,b,w,v,st,r⟩
    obtain ⟨a,c⟩ := this w v st
    exact ⟨a,c.trans (mul_le_mul_of_nonneg_left r (by positivity))⟩
  intro x y t k n w
  induction w generalizing n with
  | nil x =>
    intro _ z
    cases n with
    | zero =>
      unfold code; rw [Guard.zero]
      refine ⟨rfl,?_⟩
      unfold M; push_cast; linarith
    | succ n =>
      unfold code
      rw [Guard.stop _ _ _ _ ((h x).1.trans z)]
      refine ⟨rfl,?_⟩
      unfold M; push_cast; linarith [l x]
  | @cons x y z t v k a _ ih =>
    intro g d
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨r,s⟩ := ih (n:=n) (by omega) d
      have E := (h x).1.trans (on a).1
      unfold code at *
      rw [Guard.go _ _ _ _ E,(m a).1]
      refine ⟨r,?_⟩
      dsimp only
      push_cast
      have B : (K:ℝ)+7 ≤ (M-C : ℝ)*t := by
        unfold M
        push_cast
        nlinarith [(on a).2]
      linarith only [l x,(m a).2,s,B]

theorem Bill.loop {a : I → X} {b : I → X} {fuel time : I → ℕ}
    {T c : I → ℝ} (u : Bill F p) (e : Fixed F test)
    (on : ∀ {x y t}, p x y t → test x = true ∧ 1 ≤ t)
    (w : ∀ i, Walk p (a i) (b i) (c i) (time i))
    (f : ∀ i, time i ≤ fuel i) (z : ∀ i, test (b i) = false)
    (l : ∀ i, c i+1 ≤ T i) (pay : Paid F a fuel T) : Paid F a b T :=
  (Paid.input.pair pay).seq ((u.stop e on).paid fun i =>
    ⟨_,_,w i,f i,z i,l i⟩)



end NR15.Run
