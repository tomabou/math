import FastLDMI.Arms.TJ.Request

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j a : V}
    {k n q c u : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}

namespace Many

/-! # Many starts, ordered after extension of the ordinary support -/

structure Input (h : V → V) (B : Matrix V V K) (s D : Finset V)
    (m : V → V) (l : List V) (C : V → V → K) : Prop where
  clean : Clean h B s
  sparse : Sparse h B s D m
  closed : ∀ i ∈ s, i ∈ D → m i ∈ s
  distinct : l.Nodup
  zero : ∀ j ∈ l, blank (erased D m s) (C j)
  span : ∀ r, (∀ j ∈ l, ¬hit h B s (C j) r) → blank s r

structure Answer (V K : Type) where
  width : ℕ
  eval : (V → K) → Dag.Measured (List K)
  fetch : Scaling.Task ℕ (List V × V)

structure Rule (h : V → V) (B : Matrix V V K) (s D : Finset V)
    (m : V → V) (l : List V) (C : V → V → K)
    (F : TF.Book V K n) (source : Fin n → V) : Prop where
  count : n + (erased D m s).card = s.card
  inside : ∀ p, Supp s (F.arm p)
  clear : ∀ p, blank (erased D m s) (F.arm p)
  miss : ∀ r, blank (erased D m s) r → F.silent r → blank s r
  usable : ∀ p, ∃ r, blank (erased D m s) r ∧ F.starts r p
  pick : ∀ p, Packet h s (F.pick p) ∧ source p ∈ l
  first : ∀ r, blank (erased D m s) r → ∀ p, F.starts r p →
    KernelTest B (F.pick p) (C (source p)) r
  best : ∀ r, blank (erased D m s) r → ∀ p, F.starts r p →
    ∀ t, F.pick p ⊆ t → Packet h s t → ∀ j ∈ l, l.idxOf j ≤ l.idxOf (source p) →
    KernelTest B t (C j) r → F.pick p = t ∧ j = source p

def bill (c n a : ℕ) := c*(n+1)*(n+1+a)

structure Good (o : Answer V K) (F : TF.Book V K n)
    (source : Fin n → V) (c b a : ℕ) : Prop where
  size : o.width = n
  run : ∀ r, (o.eval r).result = List.ofFn (fun i => r ⬝ᵥ F.arm i)
  time : ∀ r, (o.eval r).time ≤ c*(b+1)
  det : o.fetch.Deterministic
  fetch : ∀ p, ∃ l, o.fetch.Under p.val (l,source p) (bill c b a) ∧
    l.Nodup ∧ l.toFinset = F.pick p

abbrev Query (V K : Type) :=
  (V → V) × Matrix V V K × Finset V × Finset V × (V → V) × List V × (V → V → K)

abbrev Solver (V K : Type) := Scaling.Task (Query V K) (Answer V K)

structure Serves (z : Solver V K) (k c : ℕ) : Prop where
  det : z.Deterministic
  solve : ∀ {h : V → V} {B : Matrix V V K} {s D m l C},
    Input h B s D m l C → s.card ≤ 2^k →
    ∃ o, z.Under (h,B,s,D,m,l,C) o (bill c s.card l.length) ∧
      ∃ n, ∃ F : TF.Book V K n, ∃ j, Rule h B s D m l C F j ∧ Good o F j c s.card l.length

end Many

end
end FastLDMI.Arms.TJ
