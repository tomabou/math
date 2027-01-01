import FastLDMI.Tier.Weak.Masks

/-! # Two applications of common movement at the same width -/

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


open Pulse

def link (v w : Store V K × Action V K) := do
  let x ← Pulse.fst w
  let f ← Pulse.snd v
  let u ← Pulse.snd w
  let k ← ref (compose f u)
  Pulse.join x k

variable {v w : Store V K × Action V K} {r₀ : Axis V}

theorem link_time (v w : Store V K × Action V K) : (link v w).time = 15 := rfl

theorem combine (s : Schedule m δ P Y x L g t p b)
    (z : Effect P x v.1 L M g (group x.q t 1) b A)
    (k : Applies v.2 A a)
    (h : Gliding.Weak.Done m P Y v.1 M g (group x.q t 0) b (δ-b) a w) :
    (link v w).Ensures (Transport m δ P Y x L g t p b (a+1+a)) 15 := by
  obtain ⟨n,c,d,N,B,u,f,j⟩ := h
  rw [show δ - b - b = δ - 2*b by omega] at c
  simp only [Ensures,link_time,link,bind_time,bind_val,Pulse.fst,Pulse.snd,
    Pulse.join,ref_time,ref_val]
  exact ⟨⟨n,c,d,_,_,u,s.pair z f,k.compose_ok j⟩,le_rfl⟩

def two (alg : Algorithm V K) (v : Axis V) (x : Store V K)
    (mate : V → V) (owner : V → Option V) (g : V → V) (t r : Finset V) (b : ℕ) := do
  let f ← alg v x mate owner g t b
  let y ← Pulse.fst f
  let u ← alg v y mate owner g r b
  link f u

theorem two_ok (svc : Gliding.Weak.Service n κ alg)
    (s : Schedule m δ P Y x L g t p b) (a : r₀.len ≤ n) (z : b ≤ n) :
    (two alg r₀ x P.mate Y.owner g (group x.q t 1) (group x.q t 0) b).Ensures
      (Transport m δ P Y x L g t p b (Gliding.Weak.charge n κ b+1+Gliding.Weak.charge n κ b))
      (Gliding.Weak.charge n κ b+1+(3+(Gliding.Weak.charge n κ b+1+15))) := by
  unfold two
  refine (svc.run r₀ a z s.first).then_do ?_
  rintro y ⟨j,k,w,M,B,c,e,l⟩
  refine Pulse.fixed (show (Pulse.fst y).val = y.1 from rfl) (n:=2) le_rfl ?_
  refine (svc.run r₀ a z (s.second e c j k w)).then_do ?_
  intro u f
  exact combine s e l f

end
end FastLDMI.Tier.Weak
