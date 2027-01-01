import PfaffianRecognition.UniformFormula

/-!
# Uniform scans through the sparse grid
-/
noncomputable section
set_option autoImplicit false
namespace Pfaffian.Template
open BoundedRank WS
open scoped Classical
local instance : Height Bit := trivialHeight Bit

variable {F : Type} [Field F] [Height F] {R X Y : Dim → Type}
  {B : ∀ i, Backend F Bit (R i)}
  [∀ i, Carrier F (X i)] [∀ i, Carrier F (Y i)]
  {m g H a b : Dim → ℕ} {P : ∀ i, X i → Prop}

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

theorem tree_weaken {X Y R : Type} [Carrier F X] [Carrier F Y]
    {P : X → Prop} {f : X → Y} {n m : ℕ} (A : Backend F Bit R) (e : Cert F P f n)
    (h : n ≤ m) : tree A (e.weaken h) = tree A e := rfl

theorem tree_scan {X Y R ι : Type} [Carrier F X] [Carrier F Y] [Index ι] [Fintype ι]
    {P : X → Prop} {f : X → ι → Option Y} {n : ℕ} (A : Backend F Bit R)
    (e : Cert F (fun q : X × ι => P q.1) (fun q => f q.1 q.2) n) :
    tree A (Cert.scan (P := P) (f := f) e) =
      .pair (.tag .scan) (.pair (layout (Index.layout (ι := ι))) (tree A e)) := rfl

theorem walk_fixed (s : Fixed B) (hm : PBound Dim.size m) (hg : PBound Dim.size g)
    {x : ∀ i, X i → Fin (g i) → F} {p : ∀ i, X i → Point (m i) F → Option (Y i)}
    (L : ℕ) (grid : ∀ i, Cert F (P i) (x i) (a i))
    (bound : ∀ i v, P i v → ∀ j, ht (x i v j) ≤ H i)
    (check : ∀ i, Cert F (fun q : X i × Point (m i) F => P i q.1 ∧ ∀ j, ht (q.2 j) ≤ H i)
       (fun q => p i q.1 q.2) (b i))
    (hx : Uniform fun i => tree (B i) (grid i))
    (hp : Uniform fun i => tree (B i) (check i)) :
    Uniform fun i => tree (B i) (certWalk (p := p i) L (grid i) (bound i) (check i)) := by
  cases s
  induction L generalizing X a b with
  | zero => trace_tree
  | succ L ih =>
    simp only [certWalk,Nat.recAux,tree_weaken,tree_scan]
    refine Uniform.pair (.tag _) (.pair ?_ ?_)
    · trace_tree
    · apply ih <;> trace_tree

theorem find_fixed (s : Fixed B) (hm : PBound Dim.size m) (hg : PBound Dim.size g)
    {x : ∀ i, X i → Fin (g i) → F} {p : ∀ i, X i → Point (m i) F → Bool}
    (L : ℕ) (grid : ∀ i, Cert F (P i) (x i) (a i))
    (bound : ∀ i v, P i v → ∀ j, ht (x i v j) ≤ H i)
    (check : ∀ i, Cert F (fun q : X i × Point (m i) F => P i q.1 ∧ ∀ j, ht (q.2 j) ≤ H i)
       (fun q => p i q.1 q.2) (b i))
    (hx : Uniform fun i => tree (B i) (grid i))
    (hp : Uniform fun i => tree (B i) (check i)) :
    Uniform fun i => tree (B i) (certFindSmall (p := p i) L (grid i) (bound i) (check i)) := by
  cases L with
  | zero => trace_tree
  | succ L =>
    simp only [certFindSmall]
    apply walk_fixed s hm hg <;> trace_tree

end Pfaffian.Template
