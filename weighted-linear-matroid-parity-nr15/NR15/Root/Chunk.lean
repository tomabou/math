import NR15.Root.Hood

/-! Bipartite preparation on a heavy chain. The source stack stays
fixed. A deletion of an opposite name charges each source once. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Chain
open NR53 NR15.Run Finset RangeCheck
variable {F : Type} [Field F] [DecidableEq F]
  {A : Grid F} {l u : Stack} {i j k n : ℕ} {U V : Finset ℕ}
  {d : Bank} {r : Index}

abbrev Chunk (F : Type) := (Stack × Atlas F) × Hood
def sources (x : Chunk F) := x.1.1
def atlas (x : Chunk F) := x.1.2
def labels (x : Chunk F) := RangeCheck.part (tree (atlas x))
def count (x : Chunk F) := width (atlas x)
def cache (A : Grid F) (U : Finset ℕ) (x : Chunk F) (d : Bank) (r : Index) :=
  Certified A U (labels x) (count x) d r

structure Good (A : Grid F) (U V : Finset ℕ) (n k : ℕ) (x : Chunk F) : Prop where
  names : Stack.Lists (sources x) U
  height : count x = k+1
  depth : k+1 ≤ n
  loaded : Loaded A (sources x) (atlas x) V
  adj : Adjacent A (sources x) x.2 V

variable {x : Chunk F}

def init (A : Grid F) (l u : Stack) : Chunk F :=
  ((l,install A l u u.1),contacts A l u u.1)

theorem initial (A : Grid F) (h : Stack.Lists l U) (g : Stack.Lists u V)
    (b : u.1+1 ≤ n) : Good A U V n u.1 (init A l u) := by
  obtain ⟨p,m,_⟩ := install_prop A l g le_rfl
  have t := contacts_adj A l g le_rfl
  have e : support (u.front u.1) = V := g.1
  rw [e] at m t
  exact ⟨h,p,b,m,t⟩

def remove (A : Grid F) (x : Chunk F) (i : ℕ) : Chunk F :=
  ((sources x,del A (sources x) (atlas x) i),modify A (sources x) x.2 i false)

theorem Good.remove (p : Good A U V n k x) (f : i ∈ V) :
    Good A U (V.erase i) n k (Chain.remove A x i) :=
  ⟨p.names,p.height,p.depth,p.loaded.drop f,p.adj.shrink f⟩

theorem cache.remove (p : cache A U x d r) (i : ℕ) : cache A U (Chain.remove A x i) d r :=
  p.delete (fun v _ => del_subset A (sources x) (atlas x) i v)

def Setup : Row (Init F) (Chunk F) := fun z x t =>
  1 ≤ t ∧ x.1.1 = z.1.2 ∧ Build z x.1.2 t ∧ Draw z x.2 t

theorem pay_setup : Bill F (Setup (F:=F)) := by
  apply Bill.uniform
  intro I a b t h
  have p := Paid.input (F:=F) (a:=a) (T:=t)
  exact ((p.fst.snd.pair (pay_build.paid (b:=fun i => (b i).1.2) (fun i => (h i).2.2.1))).pair
    (pay_draw.paid (b:=fun i => (b i).2) (fun i => (h i).2.2.2))).congr
      (fun i => Prod.ext (Prod.ext (h i).2.1.symm rfl) rfl)

theorem setup (A : Grid F) (l : Stack) (h : u.1+1 ≤ n) :
    Setup ((A,l),u) (init A l u) (price n l.1 u.1) :=
  ⟨by simp [price]; positivity,rfl,build A l h,draw ..⟩

abbrev Item (F : Type) := Grid F × Chunk F × ℕ
def dropJob (z : Item F) : Action F :=
  ((z.1,sources z.2.1),atlas z.2.1,posAt (atlas z.2.1) z.2.2,0)
def dropAdj (z : Item F) : EditHood F :=
  ((z.1,sources z.2.1),z.2.1.2,z.2.2,false)
def Drop : Row (Item F) (Chunk F) := fun z y t =>
  1 ≤ t ∧ y.1.1 = z.2.1.1.1 ∧ Act (dropJob z) y.1.2 t ∧ Alter (dropAdj z) y.2 t

theorem pay_drop : Bill F (Drop (F:=F)) := by
  apply Bill.uniform
  intro I a b t h
  have g : Budget t := fun i => (h i).1
  have p := Paid.input (F:=F) (a:=a) (T:=t)
  have q := ((show Fixed F (dropJob (F:=F)) by circuit).paid a g).seq
    (pay_act.paid (b:=fun i => (b i).1.2) fun i => (h i).2.2.1)
  have s := ((show Fixed F (dropAdj (F:=F)) by circuit).paid a g).seq
    (paid_alter.paid (b:=fun i => (b i).2) fun i => (h i).2.2.2)
  exact ((p.snd.fst.fst.fst.pair q).pair s).congr
      (fun i => Prod.ext (Prod.ext (h i).2.1.symm rfl) rfl)

theorem Good.drop (p : Good A U V n k x) (f : i ∈ V) :
    Drop (A,x,i) (Chain.remove A x i) (charge n U.card) := by
  have y := (mem_Ico.mp (p.loaded.bound _ f)).2
  have b : width (atlas x) ≤ n := p.height.trans_le p.depth
  rw [← p.names.2]
  refine ⟨charge_pos _ _,rfl,
    do_act (n:=n) (i:=posAt (atlas x) i) (j:=0) (by omega),charge_pos _ _,?_,rfl⟩
  exact Nat.cast_le.mpr (((Nat.le_succ _).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))).trans (Nat.le_succ _))

end NR15.Root.DNS.Chain
