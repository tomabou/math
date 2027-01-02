import NR15.Tier.Terminal
import NR15.Tier.Physical
import NR15.Tier.Greedy
import NR15.Tier.WeightedCode

/-!
End-to-end extraction rule for a terminal dictionary and a numerical
batch. Its selector is the scalar program of Profile.indexed_paid.
The values of the batch may be arbitrary nonzero multiples, including
independently chosen signs. The only required order on the numerical
priorities is the order of the primary candidate values.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Builder
open NR53 Matrix Ordinary Sum NR53.Skew Set
variable {F W D U : Type} [Field F] [Fintype W] [DecidableEq W]
  [LinearOrder D] [Fintype U] [DecidableEq U]
  {x : Input F} {K : Matrix (B x) W F} {f : B x ⊕ W → F}
  {leg : Y x → B x ⊕ W}
  {A : Matrix (Positions x) (Positions x) F}
  {E : (U → F) →ₗ[F] (Option (Positions x) → F)}
  {R : (Option (Positions x) → F) →ₗ[F] (U → F)}
  {u : Labels x → U → F} {a : U → ℤ} {z : P x → Bool}
  {key : Labels x → D}

structure Dictionary (x : Input F) (A : Matrix (Positions x) (Positions x) F)
    (E : (U → F) →ₗ[F] (Option (Positions x) → F))
    (R : (Option (Positions x) → F) →ₗ[F] (U → F))
    (u : Labels x → U → F) (a : U → ℤ) (z : P x → Bool) : Prop where
  physical : Physical x A
  ret : ∀ y, R (E (u y)) = u y
  rsp : ∀ y, Response F (padded (border A (fieldAt x)) (switched x y)) (E (u y))
  lo : Lower a (charge x z) u
  ht : Hits a (charge x z) u

theorem Dictionary.labels (q : Dictionary x A E R u a z)
    (p : Represents x K f leg (locY x))
    (inj : Function.Injective key) (ord : ∀ y t, key y < key t → charge x z y ≤ charge x z t) :
    greedy F (equalPart a (charge x z) u) key = greedy F (family K f leg) key := by
  apply terminal_profile (R := R.comp (gather F (onPairs x)))
    (E := (lookup F (onPairs x)).comp E) p _ _ q.lo q.ht inj ord
  · intro y
    simp only [LinearMap.comp_apply,onPairs_left,q.ret]
  · intro y
    exact q.physical.model _ (q.rsp y)

variable [DecidableEq F] {m n : ℕ} {l : Fin m → Labels x}

theorem Dictionary.extract (q : Dictionary x A E R u a z)
    (h : 0 < black x) (p : Represents x K f leg (locY x))
    (inj : Function.Injective key) (ord : ∀ y t, key y < key t → charge x z y ≤ charge x z t)
    (labels : greedy F (equalPart a (charge x z) u) key ⊆ range l)
    (X : Grid F) (v : Mem ℤ)
    (order : ∀ i j : Fin m, v i.val ≤ v j.val → score x (l i) ≤ score x (l j))
    (enc : (B x ⊕ W → F) →ₗ[F] (Fin n → F)) (dec : (Fin n → F) →ₗ[F] (B x ⊕ W → F))
    (back : ∀ i, dec (enc (wanted K f leg (l i))) = wanted K f leg (l i))
    (sc : ∀ i, ∃ t : F, t ≠ 0 ∧ (block n m X).col i = t • enc (wanted K f leg (l i))) :
    Tiers F (wanted K f leg) (score x)
      (l ∘ Profile.pivot (min n m) m (Profile.weighted n m X v)) := by
  apply Tiers.of_complete (v := wanted K f leg) (w := score x) (c := l)
    (Profile.real_tiers (u := wanted K f leg ∘ l) (w := score x ∘ l) X v order enc dec back sc)
  apply terminal_complete (R := R.comp (gather F (onPairs x)))
    (E := (lookup F (onPairs x)).comp E) h p _ _ q.lo q.ht inj ord labels
  · intro y
    simp only [LinearMap.comp_apply,onPairs_left,q.ret]
  · intro y
    exact q.physical.model _ (q.rsp y)

end NR15.Tier.Builder
