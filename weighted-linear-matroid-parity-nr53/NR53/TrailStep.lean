import NR53.SheetResult

/-! Keep the exact distances on all axes, including column pairs located inside a compressed edge. The extra point is the current centre. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys
open Matrix Finset Module Skew Classical
variable {F I V E U : Type} [Field F] [Fintype I] [Fintype V] [Fintype E]
  {r p h : ℕ} {A : Mat F r p} {J K : Selection p} {w : Fin p → ℤ}

section

structure Trail (V : Type) where
  gap : Option V → Option V → ℤ
  zero : ∀ i, gap i i = 0
  flip : ∀ i j, gap i j = gap j i
  triangle : ∀ i j k, gap i k ≤ gap i j + gap j k

namespace Trail
variable (D : Trail V)
def dist (x y : V) := D.gap (some x) (some y)
def depth (x : V) := D.gap none (some x)

def blank (V : Type) : Trail V where
  gap _ _ := 0
  zero _ := rfl
  flip _ _ := rfl
  triangle _ _ _ := by simp

def pull (f : U → Option V) : Trail U where
  gap x y := D.gap (x.bind f) (y.bind f)
  zero _ := D.zero _
  flip _ _ := D.flip _ _
  triangle _ _ _ := D.triangle _ _ _

def move (L : Set V) (d : ℕ) : Trail V where
  gap x y := D.gap x y +
    if (x ∈ some '' L ↔ y ∈ some '' L) then 0 else (d:ℤ)
  zero i := by simp [D.zero]
  flip i j := by rw [D.flip i j];congr 1; exact if_congr (iff_comm) rfl rfl
  triangle i j k := by
    have := D.triangle i j k
    split_ifs <;> first | omega | tauto

def extend (L : Set V) (d : ℕ) : Trail (Extended V) :=
  (D.pull (fun x : Extended V => x.join)).move (insert (some none) (oldAt '' L)) d

theorem self (x : V) : D.dist x x = 0 := D.zero _
theorem swap (x y : V) : D.dist x y = D.dist y x := D.flip _ _
theorem tri (x y z : V) : D.dist x z ≤ D.dist x y + D.dist y z := D.triangle _ _ _
theorem via (x y : V) : D.dist x y ≤ D.depth x + D.depth y := by
  rw [depth,D.flip none]
  exact D.triangle _ _ _

theorem center {x : V} (h : D.depth x = 0) (y : V) : D.dist x y = D.depth y := by
  have a := D.via x y
  have b : D.depth y ≤ D.depth x + D.dist x y := D.triangle _ _ _
  omega

theorem joint {a b : V} (u : D.dist a b = 0) (x y : V) :
    D.dist x y ≤ D.dist x a + D.dist y b := by
  have h := D.tri x a y
  have l := D.tri a b y
  rw [D.swap y b]
  omega

end Trail

end

/-! Effect of a new cut on the full distance, with a new auxiliary pair or with an existing outgoing pivot. -/
namespace Trail
variable (D : Trail V) (L : Set V) (d : ℕ) (x y : V)

theorem depth_move : (D.move L d).depth x = D.depth x + if x ∈ L then (d:ℤ) else 0 := by
  simp [depth,move]

theorem dist_move : (D.move L d).dist x y =
    D.dist x y + if (x ∈ L ↔ y ∈ L) then 0 else (d:ℤ) := by
  simp [dist,move]

theorem depth_head : (D.extend L d).depth none = 0 := by
  rw [extend,depth_move]
  simp [pull,depth,D.zero,oldAt]

theorem depth_tip : (D.extend L d).depth (some none) = d := by
  rw [extend,depth_move]
  simp [pull,depth,D.zero]

theorem depth_old : (D.extend L d).depth (oldAt x) =
    D.depth x + if x ∈ L then (d:ℤ) else 0 := by
  rw [extend,depth_move]
  simp [pull,depth,oldAt]

theorem dist_old : (D.extend L d).dist (oldAt x) (oldAt y) =
    D.dist x y + if (x ∈ L ↔ y ∈ L) then 0 else (d:ℤ) := by
  rw [extend,dist_move]
  simp [pull,dist,oldAt]

theorem dist_tip : (D.extend L d).dist (some none) (oldAt x) =
    D.depth x + if x ∈ L then 0 else (d:ℤ) := by
  rw [extend,dist_move]
  simp [pull,dist,depth,oldAt]

theorem dist_wire : (D.extend L d).dist none (some none) = d := by
  rw [center _ (depth_head _ _ _),depth_tip]

end Trail

/-! A full-distance witness. Only positions that survive as actual rows have to agree with the compressed cuts. -/
section

namespace FieldBook
variable {Z : FieldBook F I E V}
def fixedSite (Z : FieldBook F I E V) (x : V) :=
  Z.side x = 1 ∨ ∃ e b, x = Z.names.extra e b

structure Projected (Z : FieldBook F I E V) (D : Trail V) (s : I → ℤ) (root : I → I) : Prop where
  realSide : ∀ i, Z.side (Z.names.first i) = s i
  together : ∀ i k, root i = root k → Z.cuts.Together (Z.names.first i) (Z.names.first k)
  paired : ∀ i k, root i = root k → D.dist (Z.names.first i) (Z.names.first k) = 0
  signs : ∀ e, Z.side (Z.names.extra e false) = 1 ∨ Z.side (Z.names.extra e false) = -1
  across : ∀ e, Z.side (Z.names.extra e true) = -Z.side (Z.names.extra e false)
  raised : ∀ e, Z.fee (Z.names.extra e false) + Z.fee (Z.names.extra e true) = Z.cuts.len e
  split : ∀ e f, (Z.names.extra e false ∈ Z.cuts.part f ↔ Z.names.extra e true ∈ Z.cuts.part f) ↔ e ≠ f
  nested : Z.cuts.Nested
  alt : Alt Z.mat
  legal : ∀ x y, Z.mat x y ≠ 0 →
    Z.side x + Z.side y = 0 ∧ D.dist x y ≤ Z.fee x + Z.fee y
  depth : ∀ x, Z.fixedSite x → Z.cuts.depth x = D.depth x
  dist : ∀ x y, Z.fixedSite x → Z.fixedSite y → Z.cuts.dist x y = D.dist x y

end FieldBook

namespace Table

structure Interior (Z : Table F p h V) (D : Trail V) (A : Mat F r p)
    (J : Selection p) (w : Fin p → ℤ) : Prop where
  fits : Z.Projected D (basisSide J) pairTag
  row : ∀ e, Z.side (Z.names.extra e false) = 1
  sum_price : ∀ i, Z.fee (Z.names.first (i,false)) + Z.fee (Z.names.first (i,true)) =
    if i ∈ J then -(2*w i) else 2*w i
  even : ∀ x, (Z.fee x - D.depth x) % 2 = 0
  bases : ∀ K, Z.keepAt (exchanged J K) ↔ CompletePairs A K

end Table

end

end NR53.Phys
