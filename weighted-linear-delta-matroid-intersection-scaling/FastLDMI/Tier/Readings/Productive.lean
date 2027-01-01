import FastLDMI.Tier.Readings.Initialize

/-! # The delivered data satisfy the balanced restoration interface -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Readings
open Polar Bundle Arbor Motion Port Sectional Traverse Expose WeakPrice Balance Chronology Pulse
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
  {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
  {X A B : Matrix V V K} {x y : Traverse.State V K} {c d : V → Prop} {h i j : V}
  {q : V → ℤ} {e : U → V} {C D J : Finset V}
  {m n a b s R : ℕ} {δ l : ℤ} {s₀ : Traverse.Entry V K}
  {v : Axis V} {u : Store V K} {z : Traverse.View V K} {f : V → K}
  {r t : Balance.Moment V} {j₀ : Balance.Cut V} {E : List (Balance.Cut V)}
  {σ τ₀ : V → V} {p : V → ℤ} {w : ℕ → Point V K} {G H : Point V K}
  {O : Matrix V V K} {c₀ : V → Twig V K} {u₀ : Bed V K} {es : List (Traverse.Entry V K)}
  {g k τ : V → V} {T : Balance.Agenda V} {ξ : WeakPrice.Base V K}


variable {b₀ b₁ : Booklet V K}
  {χ : V → List V} {ds : List V} {T₀ : Agenda V}

variable {b₂ b₃ : Desk V K}

variable {r₀ : Stream.Report V K v.len}

def data (v : Axis V) (y : Traverse.State V K) (j : Stream.Report V K v.len)
    (b : Desk V K) : Balance.Product V K :=
  ⟨blank y,(readSquare v j).val,b.book.matrix,b.cuts⟩

theorem delivered (r : Tiny.Quote m s R P Q Y u L D J)
    (o : Stream.Output v (policy s) u Y a b y r₀ a b)
    (d : Expose.Path s P y M r₀.tape (beginFrom u Y) L)
    (z : Tiny.Roots m ((↑(R*s):ℤ)-s) P Q Y (blank y) M D J)
    (c : Current s P y M r₀.tape (beginFrom u Y) L A X b₂)
    (v₀ : v.len ≤ n) :
    Issued m s R n P Q Y u L D J (data v y r₀ b₂) := by
  obtain ⟨ξ,p,q,b,d₀,e,t,g,w,i,a,j⟩ := assemble r z c.summary b₂.book.matrix
  have mate : ξ.mate = P.mate := by rw [Base.mate,p]
  refine ⟨ξ,b₂.cuts,p,q,b,?_,c.ledger.done mate g d₀ w i,?_,a,j,?_⟩
  · rw [data,square_val,output o d c.summary,Balance.product,d₀,t,g]
  · have h := c.cap
    have y := d.steps
    have m := v.length_eq
    omega
  rw [p,q,b,d₀,e]
  exact z

def pack (v : Axis V) (y : Traverse.State V K) (j : Stream.Report V K v.len)
    (b : Desk V K) := do
  let r ← ref b.book
  let R ← ref r.matrix
  let T ← ref b.cuts
  let u ← Expose.reset v y
  let X ← readSquare v j
  ref (Balance.Product.mk u X R T)

theorem pack_val (v : Axis V) (y : Traverse.State V K) (j : Stream.Report V K v.len)
    (b : Desk V K) : (pack v y j b).val = data v y j b := rfl

theorem pack_time (v : Axis V) (y : Traverse.State V K) (j : Stream.Report V K v.len)
    (b : Desk V K) (v₀ : v.len ≤ n) :
    (pack v y j b).time ≤ 50*(n+1)^2 := by
  have u := reset_cost v y
  have p := square_cost v j
  simp only [pack,bind_time,ref_time]
  nlinarith [Nat.mul_le_mul v₀ v₀]
end
end FastLDMI.Tier.Readings
