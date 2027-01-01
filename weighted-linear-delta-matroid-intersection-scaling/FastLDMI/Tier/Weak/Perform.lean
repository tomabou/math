import FastLDMI.Tier.Weak.Unload

/-! # Q6 on a single ambient axis set -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Weak
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak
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


open Pulse

def exportResult (v : Axis V) (t : Finset V) (q : V → ℤ) (w : Store V K × Action V K) := do
  let y ← Pulse.fst w
  let f ← Pulse.snd w
  let z ← unload v t q y
  Pulse.join z f

def Response (m : ℕ) (δ : ℤ) (P : Book V K) (Y : Bin V K)
    (x : Store V K) (L : Polar.Change V K) (g : V → V)
    (p : V → ℤ) (F : Matrix V V K) (b a : ℕ) (w : Store V K × Action V K) :=
  Normal m Y All w.1 ∧ Clear Y All w.1 (δ-2*b) ∧ Place w.1 g ∧
  ∃ M A, Cache P Y All w.1 M ∧ Answer P x w.1 L M g p F b A ∧ Applies w.2 A a

theorem export_ok (v : Axis V)
    (d : Query m δ P Y x L g p F b) {w : Store V K × Action V K}
    (r : Transport m δ P Y (attach P.mate x p F b) L g (singles P.mate) p b a w) :
    (exportResult v (singles P.mate) x.q w).Ensures (Response m δ P Y x L g p F b a)
      (34+v.len*13+v.len*(8+v.len*29)) := by
  obtain ⟨j,u,y,M,A,h,k,e⟩ := r
  simp only [exportResult,Ensures,bind_val,bind_time,Pulse.fst,Pulse.snd,unload_val,Pulse.join]
  have t := unload_time v (singles P.mate) x.q w.1
  exact ⟨⟨j,u,restored_place y _ _,_,_,recovered h x,answer d h k,e⟩,by omega⟩

def perform (alg : Algorithm V K) (v : Axis V) (x : Store V K)
    (mate : V → V) (owner : V → Option V) (g : V → V)
    (p : V → ℤ) (F : Matrix V V K) (b : ℕ) := do
  let q ← ref x.q
  let t ← screen v mate false
  let y ← load v t x p F b
  let o ← lower alg v y mate owner g t b
  exportResult v t q o

def fare (n κ b : ℕ) := Gliding.Weak.charge n (2*κ+300) b

private theorem estimate {i : ℕ} (w : i ≤ n) :
    2+(4+i*15+1+(27+i*17+i*(8+i*35)+1+(allowance n κ b+1+(34+i*13+i*(8+i*29))))) ≤
      fare n κ b := by
  have p : (n+1)^2 ≤ (n+1)^2 * Numeric.Dispatch.root b :=
    Nat.le_mul_of_pos_right _ (Numeric.Dispatch.root_pos _)
  unfold fare allowance Gliding.Weak.charge
  linarith [Nat.mul_le_mul w w,Nat.zero_le (n^2)]

theorem perform_ok (svc : Gliding.Weak.Service n κ alg)
    (d : Query m δ P Y x L g p F b)
    (v : Axis V) (a : v.len ≤ n) (z : b ≤ n) :
    (perform alg v x P.mate Y.owner g p F b).Ensures
      (Response m δ P Y x L g p F b (allowance n κ b)) (fare n κ b) := by
  refine Ensures.mono ?_ (estimate a)
  unfold perform
  refine Pulse.local_read ?_
  refine Pulse.fixed (screen_neg v P.mate) (screen_time _ _ _) ?_
  refine Pulse.fixed (load_val v P.mate x p F b) (load_time _ _ _ _ _ _) ?_
  refine (lower_ok svc d.schedule v a z).then_do ?_
  exact fun _ k => export_ok _ d k

end
end FastLDMI.Tier.Weak
