import FastLDMI.Global.Concrete.Parameters

/-! # Literal finite coefficient tables for the fixed multiplication routines -/

namespace FastLDMI.Global.Concrete.Listing
open Blocking.Tree Blocking.Tree.Tier Blocking.Route.Pipe.Memo.Conveyor.Scalar
noncomputable section
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 240000


/-- A literal grid has only separately addressed integer cells.
These descriptions are for checking what is fixed at compile time. -/
abbrev Grid := List (List (List ℤ))
abbrev Shape := ℕ × ℕ × ℕ × ℕ × ℕ
abbrev Block := Shape × Grid × Grid × Grid
abbrev Directory := ℕ × List Block
abbrev Package := Block × Block × Directory

variable {A B : Type} {n a b c r : ℕ}

def array (f : A → B) (x : Fin n → A) := List.ofFn (fun i => f (x i))

theorem array_unique {f : A → B} (h : Function.Injective f) :
    Function.Injective (array (n:=n) f) := by
  intro x y e
  exact funext fun i => h (congrFun (List.ofFn_injective e) i)

def grid (x : MM.Tensor ℤ r a b) : Grid := array (array (array id)) x

theorem grid_unique : Function.Injective (grid (r:=r) (a:=a) (b:=b)) :=
  array_unique (array_unique (array_unique Function.injective_id))

def block (s : MM.Seed) : Block :=
  ((s.base,s.a,s.b,s.c,s.rank),grid s.tables.1,grid s.tables.2.1,grid s.tables.2.2)

theorem block_unique : Function.Injective block := by
  rintro ⟨q,h,a,b,c,r,X,Y,Z⟩ ⟨q',h',a',b',c',r',X',Y',Z'⟩ e
  simp only [block,Prod.mk.injEq] at e
  obtain ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,u,v,w⟩ := e
  rw [grid_unique u,grid_unique v,grid_unique w]

def directory (d : MM.Bank) : Directory := (d.steps,array block d.seeds)

theorem directory_unique : Function.Injective directory := by
  rintro ⟨q,h,f⟩ ⟨q',h',f'⟩ e
  simp only [directory,Prod.mk.injEq] at e
  obtain ⟨rfl,z⟩ := e
  rw [array_unique block_unique z]

def package (m : MM.Kernels) : Package :=
  (block m.wide,block m.thin,directory m.menu)

theorem package_unique : Function.Injective package := by
  rintro ⟨x,y,z⟩ ⟨x',y',z'⟩ e
  simp only [package,Prod.mk.injEq] at e
  obtain ⟨u,v,w⟩ := e
  rw [block_unique u,block_unique v,directory_unique w]

end
end FastLDMI.Global.Concrete.Listing
