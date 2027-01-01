import FastLDMI.Arms.TJ.Coat.Mask

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Coat

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j a : V}
    {k n q c : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}

variable {G : TF.Book V K n} {u : ℕ → Bool} {Y : Shield.Pins V}
open Shield

def cover (d : Axis V) (s D : Finset V) (f : (V → K) → ℕ → K → Measured K)
    (eval : (V → K) → Measured (List K)) (r : V → K) : Measured (List K) :=
  let x := clear D r (Coordinates.order d s)
  let y := eval x.result
  let z := revise (f r) y.result 0
  ⟨z.result,x.time+y.time+z.time+steps [.read,.read,.jump,.read,.jump,.read,.read,.jump]⟩

def wrap (d : Axis V) (s D : Finset V) (f : (V → K) → ℕ → K → Measured K)
    (E : TF.Engine V K) : TF.Engine V K := ⟨E.width,cover d s D f E.eval,E.fetch⟩

structure Runs (D : Finset V) (eval : (V → K) → Measured (List K))
    (F : TF.Book V K n) (c : ℕ) : Prop where
  out : ∀ r, blank D r → (eval r).result = List.ofFn (fun i => r ⬝ᵥ F.arm i)
  cost : ∀ r, (eval r).time ≤ c*(n+1)

structure Partial (D : Finset V) (E : TF.Engine V K) (F : TF.Book V K n) (c : ℕ) : Prop
    extends Runs D E.eval F c where
  size : E.width = n
  exists_fetch : ∀ i : Fin n, ∃ s t, E.fetch i.val s t
  fetch_spec : ∀ i : Fin n, ∀ s t, E.fetch i.val s t →
    s.Nodup ∧ s.toFinset = F.pick i ∧ t ≤ c*(n+1)^2

theorem partial_of_good (a : TF.Good E F c) (D : Finset V) : Partial D E F c :=
  ⟨⟨fun r _ => a.run r,a.time⟩,a.size,a.exists_fetch,a.fetch_spec⟩

variable {f : (V → K) → ℕ → K → Measured K} {eval : (V → K) → Measured (List K)}

theorem cover_runs (d : Axis V) (m : D ⊆ s) (l : s.card ≤ n+1) (a : Runs D eval F c)
    (k : ∀ r i x, (f r i x).time ≤ 10)
    (g : ∀ r i, (f r i.val (drop D r ⬝ᵥ F.arm i)).result = r ⬝ᵥ G.arm i)
    (r : V → K) :
    (cover d s D f eval r).result = List.ofFn (fun i => r ⬝ᵥ G.arm i) ∧
    (cover d s D f eval r).time ≤ (c+60)*(n+1) := by
  obtain ⟨b,t⟩ := edit d m r
  have x := a.out _ (blank_drop D r)
  have z := revise_time (k r) (List.ofFn (fun i => drop D r ⬝ᵥ F.arm i)) 0
  have h := a.cost (drop D r)
  simp only [List.length_ofFn] at z
  dsimp only [cover]
  rw [b,t,x,revise_fn]
  refine ⟨congrArg List.ofFn (funext (g r)),?_⟩
  change _+8 ≤ _
  rw [Nat.add_mul];omega

theorem wrap_good (d : Axis V) (m : D ⊆ s) (l : s.card ≤ n+1) (a : Partial D E F c)
    (k : ∀ r i x, (f r i x).time ≤ 10)
    (g : ∀ r i, (f r i.val (drop D r ⬝ᵥ F.arm i)).result = r ⬝ᵥ G.arm i)
    (e : G.pick = F.pick) :
    TF.Good (wrap d s D f E) G (c+60) := by
  have w := cover_runs d m l a.toRuns k g
  refine ⟨a.size,fun r => (w r).1,fun r => (w r).2,a.exists_fetch,?_⟩
  intro i s t b
  obtain ⟨x,y,z⟩ := a.fetch_spec i s t b
  exact ⟨x,y.trans (congrFun e.symm i),z.trans (Nat.mul_le_mul_right _ (by omega))⟩

end Coat

end
end FastLDMI.Arms.TJ
