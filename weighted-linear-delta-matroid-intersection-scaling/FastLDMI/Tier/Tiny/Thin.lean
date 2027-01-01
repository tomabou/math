import FastLDMI.Tier.Tiny.Boundary

/-! # A quadratic ambient pass and its complete transition certificate -/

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


open Pulse

def zero (K : Type) [Field K] (r : Axis V) := Pulse.fill r r (fun _ _ => ref (0:K))

theorem zero_value (K : Type) [Field K] (r : Axis V) : (zero K r).val = 0 := rfl

theorem zero_time (K : Type) [Field K] (r : Axis V) :
    (zero K r).time ≤ 6+r.len*(8+r.len*5) :=
  fill_time r r (n:=1) (fun _ _ => le_rfl)

def gather (r : Axis V) (w : Work V K) : Pulse (Store V K) := do
  let x ← ref w.output
  let a ← ref w.links
  let b ← ref x.B
  let z ← Pulse.fill r r fun i j => do
    let u ← Pulse.cell a i j
    let v ← Pulse.cell b i j
    fadd u v
  let y ← ref x.m
  let p ← ref x.q
  let t ← ref x.nodes
  let e ← ref (Bed.mk y p z)
  ref (Store.mk e t)

theorem gather_value (r : Axis V) (w : Work V K) :
    (gather r w).val = setB w.output (w.links+w.output.B) := rfl

theorem gather_time (r : Axis V) (w : Work V K) :
    (gather r w).time ≤ 22+r.len*(8+r.len*23) := by
  let step (i j : V) := do
    let u ← Pulse.cell w.links i j
    let v ← Pulse.cell w.output.B i j
    fadd u v
  have h := fill_time r r (p:=step) (n:=19) (fun _ _ => le_rfl)
  unfold step at h
  simp only [gather,bind_time,ref_time,ref_val]
  rw [show 19+4=23 from rfl] at h
  omega

def thin (alg : FastLDMI.Small.Patch V (V ⊕ V) K) (r : Axis V) (u : Axis (V ⊕ V))
    (x : Store V K) (D J : Finset V) (mate : V → V) (p q : V → ℤ) := do
  let a ← zero K r
  let y ← ref (setB x a)
  let b ← zero K r
  let X ← ref x.B
  let w ← sweep alg r u y D J mate p q X b
  gather r w

def thinFee (t n m d : ℕ) := 800*(n+1)^2 + 5*t*n*m*d

private theorem bound {a b n d : ℕ} (u : a ≤ n) :
    6+a*(8+a*5)+1+(2+(6+a*(8+a*5)+1+(2+
      (cap b n m d+1+(22+a*(8+a*23)))))) ≤ thinFee b n m d := by
  unfold cap thinFee
  linarith [Nat.mul_le_mul u u,Nat.zero_le (n*n)]

variable {r : Axis V} {u : Axis (V ⊕ V)}

theorem thin_ok
    (s : FastLDMI.Small.Service n m 4 t alg) (v : r.len ≤ n) (k : u.len ≤ 3*n) (b : m^2 ≤ 4*n)
    (z : Cache P Y All x L) (a : Roots m δ P Q Y (setB x 0) L D J) :
    (thin alg r u x D J P.mate P.pay Q.pay).Ensures
      (fun y => ∃ M A, Transition m δ Q Y x y L M A) (thinFee t n m D.card) := by
  have t : Valid alg t n m r u δ P Q Y (setB x 0) L D J x.B :=
    ⟨s,v,k,b,a,⟨fun i => z.diag _ trivial,fun i j => z.skew _ _ trivial trivial⟩,
      fun i j d => by_contra fun f => z.border _ _ trivial trivial f d⟩
  refine Ensures.mono ?_ (bound v)
  unfold thin
  refine Pulse.fixed (zero_value K r) (zero_time K r) ?_
  refine Pulse.local_read ?_
  refine Pulse.fixed (zero_value K r) (zero_time K r) ?_
  refine Pulse.local_read ?_
  refine (t.execute 0).then_do (q:=gather r) ?_
  rintro w ⟨M,A,u,e,_⟩
  refine ⟨?_,gather_time r w⟩
  rw [gather_value,e]
  exact ⟨_,_,u.rejoin z⟩

end
end FastLDMI.Tier.Tiny
