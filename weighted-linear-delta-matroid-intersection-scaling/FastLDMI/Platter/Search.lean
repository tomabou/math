import FastLDMI.Platter.ResolveView

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Platter
open Global Global.Finder Polar Bundle Arms Arbor Scaling Small Pulse Redo
noncomputable section
set_option synthInstance.maxSize 1800
variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] {F : Chart T I K} {X : Store (Axes T I) K}
    {L A : Square T I K} {x : Bed (Axes T I) K} {H D : Finset (Axes T I)}
    {Y Y₀ : Badge.Info (Axes T I) K} {z : Axes T I → Spoke.Cell (Axes T I) K}
    {N M R γ b c t n f g w a₀ m : ℕ} {ε C : ℝ}
    {d : Plan ε (Axes T I) K} {q : Cap} {h : Compressed.Catalog}
    {s : Surface (plant F) All x L}
    {tt : Axis T} {ii : Axis I} {ll : Axis (Axes T I)}

open Blocking.Tree

def opposite (k : Axes T I) := Pulse.view k
  (fun i => ref (inl i : Axes T I))
  (fun j => Pulse.view j (fun i => do
    let z ← ref (inr i : I ⊕ I)
    ref (inr z)) fun i => do
    let z ← ref (inl i : I ⊕ I)
    ref (inr z))

theorem opposite_ok (v : Axis (Axes T I)) :
    (tab v opposite).Ensures (· = mate) (4+v.len*13) := by
  constructor
  · funext i
    rcases i with i|i|i <;> rfl
  apply tab_le (n:=9)
  rintro (i|i|i) <;> exact Nat.le_of_ble_eq_true rfl

def report (j : Batch.Result T I) := do
  let u ← snd j
  let b ← snd u
  let v ← lt b 1
  test v (fun _ => ref none) (fun _ => ref (some j))

theorem report_ok (j : Finset T) (D : Finset I) (b : ℕ) :
    (report (j,D,b)).Ensures (· = if b = 0 then none else some (j,D,b)) 13 := by
  simp [report,Ensures,snd,lt,test_val,test_time]

abbrev In (T I K : Type) := Store (Axes T I) K × Square T I K ×
  (Axes T I → Spoke.Cell (Axes T I) K) × Finset T × ℕ × ℕ

def search (d : Plan ε (Axes T I) K) (tt : Axis T) (ii : Axis I)
    (u : Compressed.Uniform h C ε) (n : ℕ) (x : In T I K) := do
  let X ← fst x
  let p ← snd x
  let A ← fst p
  let l ← snd p
  let z ← fst l
  let l' ← snd l
  let live ← fst l'
  let l₀ ← snd l'
  let g ← fst l₀
  let m ← tab d.axis opposite
  let v ← form d m X A z g
  let b ← query tt ii d.axis u n v live g
  report b

def fare (d : Plan ε (Axes T I) K) (tt : Axis T) (ii : Axis I)
    (γ f t c a n m w k : ℕ) :=
  70+d.axis.len*13+setupFee d γ f t c w+
    total tt ii d.axis γ a n m w k

theorem search_ok (u : Compressed.Uniform h C ε) (tt : Axis T) (ii : Axis I)
    (s : Scene d M γ f t c g w (plant F) X L Y₀ z) (p : Alt F.mat)
    (r : Matched F X.q) (strict : ∀ e, F.tight ∅ e → e = ∅)
    (ok : Fits T I n m g w) (lim : ℕ) (use : permits d n g X.m) :
    ∃ j R b, Task.Under (procedure (search d tt ii u n))
        (X,physical (plant F) Y₀,z,F.live,g,lim) (if b = 0 then none else some (j,R,b))
        (fare d tt ii γ f t c (fee C ε n) n m w R.card) ∧ Chosen F g lim j R b := by
  have l := form_ok s
  obtain ⟨j,R,b,a,y⟩ := resolve u tt ii s.forest.toSurface p r strict l.1 ok lim use
  refine ⟨j,R,b,under ?_,y⟩
  unfold search
  apply Ensures.mono
  · apply after_time (le_refl 2)
    apply after_time (le_refl 2)
    apply after_time (le_refl 2)
    apply after_time (le_refl 2)
    apply after_time (le_refl 2)
    apply after_time (le_refl 2)
    apply after_time (le_refl 2)
    apply after_time (le_refl 2)
    apply after_time (le_refl 2)
    apply Pulse.fixed (opposite_ok _).1 (opposite_ok _).2
    apply after_time l.2
    apply Pulse.fixed a.1 a.2
    exact report_ok .. 
  unfold fare
  omega

end
end FastLDMI.Platter
