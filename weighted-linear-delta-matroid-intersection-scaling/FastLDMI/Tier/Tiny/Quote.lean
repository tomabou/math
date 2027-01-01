import FastLDMI.Tier.Tiny.Thin

/-! # Common input and output laws for weak repricing -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Tiny
open Polar Arbor Sectional Trail
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}

variable {δ : ℤ} {w w' : Work V K} {R : Matrix V V K} {l : List V}
    {E : Matrix (V ⊕ V) V K} {g : V → V} {S : Finset V}

variable {alg : FastLDMI.Small.Patch V (V ⊕ V) K} {t : ℕ}


open Flux Traverse Service

abbrev Edit (V K : Type) := ℕ → Bin V K → Store V K → Finset V → Finset V →
  (V → V) → (V → ℤ) → (V → ℤ) → Pulse (Store V K)

def Reach (m s : ℕ) (P : Book V K) (Y : Bin V K) (x : Store V K) (J : Finset V) :=
  ∀ i ∈ J, Readable (toDepth m s) (beginFrom x Y) i ∨
    Readable (toDepth m s) (beginFrom x Y) (P.mate i)

def seats (mate : V → V) :=
  (univ.filter fun i => mate i ≠ i).card ≤ (univ.filter fun i => mate i = i).card

structure Quote (m s R : ℕ) (P Q : Book V K) (Y : Bin V K)
    (x : Store V K) (L : Polar.Change V K) (D J : Finset V) : Prop where
  cache : Cache P Y All x L
  normal : Normal m Y All x
  clear : Clear Y All x (R*s : ℕ)
  account : ∃ a b, Inventory.Account m Y All a b
  increase : Raise P Q D J
  changes : Q = payment P Q.pay
  history : History m D P.mate P.pay Y (beginFrom x Y)
  shallow : Reach m s P Y x J
  height : R*s ≤ m
  room : seats P.mate

def bill (t n m R s d : ℕ) :=
  t*(n+1)^2 * Numeric.Dispatch.root (R*s) + t*n*m*d

def Serves (alg : Edit V K) (s R t n m : ℕ) :=
  ∀ {P Q Y x L D J}, Quote m s R P Q Y x L D J →
    (alg s Y x D J P.mate P.pay Q.pay).Ensures
      (fun y => ∃ M A, Transition m s Q Y x y L M A)
      (bill t n m R s D.card)

variable {r : Axis V} {u : Axis (V ⊕ V)} {s H : ℕ}

theorem Quote.short (v : Quote m 0 H P Q Y x L D J) :
    Short m x Y J := by
  intro i t
  rcases v.shallow i t with a|a
  · exact ⟨i,rfl,a⟩
  exact ⟨_,v.cache.same trivial,a⟩

theorem Quote.zero (v : Quote m 0 H P Q Y x L D J) (e : 3 ≤ m) :
    Roots m 0 P Q Y (setB x 0) L D J := by
  obtain ⟨a,b,j⟩ := v.account
  have c := v.clear
  simp only [mul_zero,Nat.cast_zero] at c
  exact roots_of_bound v.cache j v.normal c v.increase v.changes v.history
    (v.short.bound v.cache e)

theorem thin_serves
    (k : FastLDMI.Small.Service n m 4 t alg) (v : r.len ≤ n) (w : u.len ≤ 3*n)
    (b : m^2 ≤ 4*n) (e : 3 ≤ m) (y : 800+5*t ≤ a) :
    Serves (fun _ _ => thin alg r u) 0 H a n m := by
  intro P Q Y x L D J h
  have t₀ := thin_ok k v w b h.cache (h.zero e)
  rw [Nat.cast_zero]
  refine t₀.mono ?_
  simp only [thinFee,bill,Numeric.Dispatch.root,mul_zero,Nat.sqrt_zero,zero_add,mul_one]
  refine Nat.add_le_add ?_ ?_
  · exact Nat.mul_le_mul_right _ (by omega)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))

end
end FastLDMI.Tier.Tiny
