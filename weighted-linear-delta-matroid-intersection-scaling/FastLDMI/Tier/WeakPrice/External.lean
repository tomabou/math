import FastLDMI.Tier.WeakPrice.Base

/-! # The capsule acts once on the readings and twice on the complete contacts -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.WeakPrice
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak Weak
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


variable {δ : ℤ} {t r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}

variable {z : Store V K} {R : Matrix V V K} {f u : Action V K}

variable {σ τ : V → V}

variable {F G E : Matrix V V K}

variable {w l : ℤ} {k : V → V}

variable {g₁ g₂ : V → V} {q₁ q₂ : V → ℤ}

variable {X₀ X₁ : Matrix V V K}

variable {u₀ u₁ u₂ : Point V K}

variable {ξ : Base V K} {w₀ w₁ w₂ : Tiny.Work V K}

variable {v : Axis V}


open Pulse

def rotate (v : Axis V) (f : Action V K) (X : Matrix V V K) := do
  let R ← f X
  let T ← Pulse.flip v v R
  let Y ← f T
  Pulse.flip v v Y

def speed (i a : ℕ) := a+1+(6+i*(8+i*11)+1+(a+1+(6+i*(8+i*11))))

theorem rotate_ok (u : Applies f A a) (X : Matrix V V K) (v : Axis V) :
    (rotate v f X).Ensures (· = Table.inBasis A X) (speed v.len a) := by
  unfold rotate
  refine Pulse.fixed (u X).1 (u X).2 ?_
  refine Pulse.fixed (Pulse.flip_val ..) (Pulse.flip_time ..) ?_
  refine Pulse.fixed (u _).1 (u _).2 ?_
  refine ⟨?_,Pulse.flip_time ..⟩
  rw [Pulse.flip_val,transpose_mul,transpose_transpose,Table.inBasis,Matrix.mul_assoc]

def update (v : Axis V) (w : Tiny.Work V K) (o : Store V K × Action V K) := do
  let z ← Pulse.fst o
  let f ← Pulse.snd o
  let X ← ref w.links
  let E ← ref w.extra
  let B ← rotate v f X
  let H ← f E
  ref (Tiny.Work.mk z B H)

def adjusted (w : Tiny.Work V K) (z : Store V K) (B : Matrix V V K) :=
  Tiny.Work.mk z (Table.inBasis B w.links) (w.extra*B⁻¹)

theorem update_ok {s : Store V K × Action V K} (u : Applies s.2 A a)
    (w : Tiny.Work V K) (v : Axis V) :
    (update v w s).Ensures (· = adjusted w s.1 A) (10+(speed v.len a+1+(a+1+1))) := by
  unfold update
  rw [show 10+(speed v.len a+1+(a+1+1)) =
    3+(3+(2+(2+(speed v.len a+1+(a+1+1))))) by omega]
  refine Pulse.fixed (show (Pulse.fst s).val = s.1 from rfl) (show (Pulse.fst s).time ≤ 2 from le_rfl) ?_
  refine Pulse.fixed (show (Pulse.snd s).val = s.2 from rfl) (show (Pulse.snd s).time ≤ 2 from le_rfl) ?_
  refine Pulse.local_read ?_
  refine Pulse.local_read ?_

  refine Pulse.fixed (rotate_ok u w.links v).1 (rotate_ok u w.links v).2 ?_
  refine Pulse.fixed (u _).1 (u _).2 ?_
  exact ⟨rfl,le_rfl⟩

theorem Zone.turn (d : Zone ξ m δ g w₀ M A)
    (e : SameReal ξ.mate g k)
    (h : Answer ξ.Q w₀.output z M N k p F b B)
    (y : Cache ξ.Q ξ.bank All z N)
    (r : Normal m ξ.bank All z)
    (t : Clear ξ.bank All z (δ-2*b)) (f : Place z k) :
    Zone ξ m (δ-2*b) g (adjusted w₀ z B) N (B*A) := by
  have c := ((d.sweep.rename ξ.blank ξ.alternating e).moved y f h).rename
    ξ.blank ξ.alternating (k:=g) (fun i v => (e i v).symm)
  refine ⟨c,r,t,?_,?_,?_,d.last,d.clean⟩
  · intro i v
    exact (h.same i (by rw [ξ.mates]; exact v)).trans (d.single _ v)
  · change Table.inBasis B w₀.links = _
    rw [d.links,inBasis_mul]
  change w₀.extra * B⁻¹ = _
  rw [d.extra,Matrix.mul_inv_rev,Matrix.mul_assoc]

end
end FastLDMI.Tier.WeakPrice
