import FastLDMI.Adapt.Rewind

/-!
# Adaptive normalization for short forests

A single stage array is filled in order. Unused cells share harmless
references to the same dummy block. Only the new physical row receives
a scratch copy at each step.
-/

namespace FastLDMI.Adapt

open Matrix Finset LDMI Polar Polar.Frontier MM MM.Schur TimeSplit Sweep
open scoped Matrix
noncomputable section

variable {cutoff : Bool}
variable {K : Type} [Field K] {m n k r p H u M N : ℕ} {d : Bank} {C ε : ℝ}
  {i j b : Fin n} {t s : Fin k} {f g x y : Fin n → K}
  {q : Fin n → ℤ} {ℓ : Fin k → ℤ} {Z : Zones k n}
  {X Y V : Rect K k n}
variable {a : Stage K n} {w v : Fin k → Stage K n} {o : Output K k n}

def start (K : Type) [Field K] (hn : 0 < n) (k : ℕ) (q : Fin n → ℤ) :
    Result (Output K k n) :=
  let x := tabulate (Bound.given n) fun _ => ⟨(0:K),1⟩
  let y := tabulate (Bound.given n) fun _ => ⟨false,1⟩
  let a := Stage.mk ⟨0,hn⟩ x.value x.value x.value q 0 y.value []
  let z := tabulate (Bound.given k) fun _ => ⟨a,1⟩
  ⟨⟨z.value,q⟩,1+x.cost+1+y.cost+1+8+1+z.cost+2⟩

theorem start_spec (cutoff : Bool) (hn : 0 < n) (X : Rect K k n) (Z : Zones k n)
    (ℓ : Fin k → ℤ) (q : Fin n → ℤ) :
    Done cutoff X Z ℓ q (start K hn k q).value 0 ∧ (start K hn k q).cost ≤ 64*(n+k) := by
  refine ⟨⟨fun _ h => by omega,rfl⟩,?_⟩
  simp only [start,tabulate_uniform,loopCost]
  omega

variable [DecidableEq K]

def appendStage (cutoff : Bool) (hn : 0 < n) (X : Rect K k n) (Z : Zones k n) (ℓ : Fin k → ℤ)
    (o : Output K k n) (t : Fin k) : Result (Output K k n) :=
  let x := tabulate (Bound.given n) fun j => ⟨X t j,5⟩
  let a := rewind o.step x.value t.val
  let b := normalize cutoff hn a.value o.final (Z t) (ℓ t)
  ⟨advance o t b.value.1 b.value.2,1+x.cost+1+1+a.cost+1+1+2+2+b.cost+1+2+2+2⟩

theorem append_spec (hn : 0 < n) (g : Nonzero X) (h : Ordered Z) (u : Z.Support X)
    (e : Done cutoff X Z ℓ q o t.val) :
    let p := appendStage cutoff hn X Z ℓ o t
    Done cutoff X Z ℓ q p.value (t.val+1) ∧
    spent p.value.step Z (t.val+1) = spent o.step Z t.val + costUntil o.step Z t t.val ∧
    p.cost ≤ 199*n + 24*k + 12*costUntil o.step Z t t.val := by
  have a := rewind_spec (t:=t) e h u le_rfl le_rfl
  have b := normalize_spec cutoff hn o.final (e.input_ne g t) (Z t) (ℓ t)
  simp only [appendStage,tabulate_uniform,a.1]
  refine ⟨e.advance b.1 b.2.1,spent_step ..,?_⟩
  have y := a.2
  have z := b.2.2
  unfold loopCost
  omega

def shortLoop (cutoff : Bool) (hn : 0 < n) (X : Rect K k n) (Z : Zones k n)
    (ℓ : Fin k → ℤ) (q : Fin n → ℤ) : ℕ → Result (Output K k n)
  | 0 =>
    let a := start K hn k q
    ⟨a.value,1+1+a.cost⟩
  | p+1 =>
    let a := shortLoop cutoff hn X Z ℓ q p
    if h : p < k then
      let u := appendStage cutoff hn X Z ℓ a.value ⟨p,h⟩
      ⟨u.value,1+1+1+a.cost+1+1+1+5+u.cost⟩
    else ⟨a.value,1+1+1+a.cost+1+1+1⟩

def shortFee (w : Fin k → Stage K n) (Z : Zones k n) (p : ℕ) :=
  2 + 64*(n+k) + (220*n+24*k)*p + 12*spent w Z p

theorem short_spec (cutoff : Bool) (hn : 0 < n) (g : Nonzero X) (h : Ordered Z) (u : Z.Support X)
    (ℓ : Fin k → ℤ) (q : Fin n → ℤ) (y : p ≤ k) :
    let a := shortLoop cutoff hn X Z ℓ q p
    Done cutoff X Z ℓ q a.value p ∧ a.cost ≤ shortFee a.value.step Z p := by
  induction p with
  | zero =>
    obtain ⟨e,r⟩ := start_spec cutoff hn X Z ℓ q
    simp only [shortLoop]
    exact ⟨e,by unfold shortFee; omega⟩
  | succ p ih =>
    obtain ⟨e,r⟩ := ih (by omega)
    let t : Fin k := ⟨p,y⟩
    have f := append_spec (t:=t) hn g h u e
    rw [shortLoop]
    simp only [dif_pos (show p < k from y)]
    refine ⟨f.1,?_⟩
    obtain ⟨a,b⟩ := f.2
    unfold shortFee at r ⊢
    dsimp only [t] at a b
    rw [a,Nat.mul_succ]
    omega

def sparse (cutoff : Bool) (hn : 0 < n) (X : Rect K k n) (Z : Zones k n)
    (ℓ : Fin k → ℤ) (q : Fin n → ℤ) :=
  shortLoop cutoff hn X Z ℓ q k

theorem sparse_spec (cutoff : Bool) (hn : 0 < n) (g : Nonzero X) (h : Ordered Z) (u : Z.Support X)
    (y : k ≤ N) (z : n ≤ N) (b : Z.Bounded H) (ℓ : Fin k → ℤ) (q : Fin n → ℤ) :
    GoodAt cutoff X Z ℓ q (sparse cutoff hn X Z ℓ q).value ∧
    (sparse cutoff hn X Z ℓ q).cost ≤ 512*N*(k+1)+12*n*H^2 := by
  obtain ⟨e,r⟩ := short_spec cutoff hn g h u ℓ q le_rfl
  refine ⟨e,r.trans ?_⟩
  have f := spent_bound b (shortLoop cutoff hn X Z ℓ q k).value.step
  unfold shortFee
  nlinarith [Nat.mul_le_mul_right k y,Nat.mul_le_mul_right k z]

end
end FastLDMI.Adapt
