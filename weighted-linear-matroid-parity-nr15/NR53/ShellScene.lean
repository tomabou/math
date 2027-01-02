import NR53.SparseLift
import UMP.WallCrossMassPath
import UMP.WallFoldStep

/-! Addresses in a local alternating matrix. The two physical positions of a record share a slot index, and the anchor and probe occupy the last two addresses. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Shell
open Reel NR53.Topology UMP.Shell UMP.Shell.Chain UMP.Shell.Chain.Probe
open UMP.Shell.Chain.Probe.Sweep UMP.Shell.TreeTransfer
variable {F X : Type} [Field F] [DecidableEq F] {m p k n h f : ℕ}

abbrev Point (m : ℕ) := Position m
abbrev Form (F : Type) (m : ℕ) := Matrix (Point m) (Point m) F

def addr : Point m → ℕ
  | .inl i => i.val
  | .inr (.inl i) => m+i.val
  | .inr (.inr false) => 2*m
  | .inr (.inr true) => 2*m+1

def twin (m i : ℕ) := if i < m then m+i else if i < 2*m then i-m else i
def port (m i : ℕ) := if i < m then i else i-m

theorem inj : Function.Injective (@addr m) := by
  rintro (i|i|(_|_)) (j|j|(_|_)) <;> simp [addr,Fin.ext_iff] <;> omega

theorem twin_eq (x : Point m) : twin m (addr x) = addr (swap x) := by
  rcases x with i|i|(_|_) <;> simp [twin,addr,swap] <;> omega

theorem size (m : ℕ) : (positions m).length = 2*m+2 := by
  simp [positions];omega

theorem range (m : ℕ) : (positions m).map addr = List.range (2*m+2) := by
  have e : (List.finRange m).map Fin.val = List.range m := by
    apply List.ext_getElem <;> simp
  have g : (List.finRange m).map (fun i => m+i.val) = (List.range m).map (m+·) := by
    rw [← e,List.map_map];rfl
  simp only [positions,List.map_append,List.map_map,Function.comp_def,addr,
    anchor,test,List.map_cons,List.map_nil]
  rw [e,g,List.range_succ,List.range_succ]
  conv => rhs; lhs; lhs; rw [show 2*m=m+m by omega,List.range_add]
  simp

theorem fixed_twin {r i : X → ℕ} (a : Fixed F r) (b : Fixed F i) :
    Fixed F (fun z => twin (r z) (i z)) :=
  (b.lt a).by_test (a.inc b) ((b.lt ((Fixed.num 2).times a)).by_test (b.dec a) b)

theorem fixed_port {r i : X → ℕ} (a : Fixed F r) (b : Fixed F i) :
    Fixed F (fun z => port (r z) (i z)) := (b.lt a).by_test b (b.dec a)

/-! A graded alternating matrix can be supplied by a table on port classes. All nonzero contacts have complementary grades. Representatives are used only to read the common grade of a nonempty class. -/
section

abbrev PortData (F : Type) :=
  (ℕ × ℕ × ℕ) × (Mem ℕ × Mem ℕ) × Grid F × Arcs

structure Scene (F : Type) [Field F] where
  m : ℕ
  h : ℕ
  p : ℕ
  a : Point m → ℕ
  M : Form F m
  ph : p ≤ h
  start : a (anchor _) = p
  endAt : a (test _) ≤ h
  tight : Complementary (2*h+1) a M
  row : ∀ i, M (test _) i = 0
  col : ∀ i, M i (test _) = 0
  grade : Mem ℕ
  key : Mem ℕ
  grid : Grid F
  arcs : List Arc
  levels : ∀ i, grade (addr i) = a i
  read : ∀ i j, grid (key (addr i)) (key (addr j)) = M i j
  cover : ∀ i j, M i j ≠ 0 → (key (addr i),key (addr j)) ∈ arcs
  unique : arcs.Nodup

namespace Scene
variable (s : Scene F)

abbrev V := Point s.m
def port (i : s.V) := s.key (addr i)
def points := Reel.image 0 addr (positions s.m)
def raw : PortData F := ((s.m,s.h,s.p),(s.grade,s.key),s.grid,Reel.image (0,0) id s.arcs)
def cols : Transfer.Partition := ⟨s.V,addr,inj,s.port,s.key,fun _ => rfl,positions s.m,
  allPositions,distinct s.m⟩
def rank := scatter 0 s.port s.a (positions s.m)
def band (d : ℕ) := s.arcs.filter (fun e => decide (s.rank e.1 = d))
def table (d : ℕ) := Reel.image (0,0) id (s.band d)
def size : ℕ := 2*s.m+2

omit [DecidableEq F] in
theorem pos : 1 ≤ s.size := by unfold size;omega

omit [DecidableEq F] in
theorem stamp {i j : s.V} (nz : s.M i j ≠ 0) : s.rank (s.port i) = s.a i := by
  apply scatter_get ⟨i,allPositions _,rfl⟩
  intro u _ h
  have e : s.M u j = s.M i j := (s.read u j).symm.trans
    ((congrArg (fun y => s.grid y (s.port j)) h).trans (s.read i j))
  have z := s.tight u j (e.symm ▸ nz)
  have x := s.tight i j nz
  omega

omit [DecidableEq F] in
theorem cell {i j : s.V} {d : ℕ} (a : s.a i = d) (nz : s.M i j ≠ 0) :
    (s.port i,s.port j) ∈ s.band d :=
  List.mem_filter.mpr ⟨s.cover i j nz,decide_eq_true ((s.stamp nz).trans a)⟩

omit [DecidableEq F] in
theorem total {l : List ℕ} (nd : l.Nodup) :
    (l.map (fun i => (s.band i).length)).sum ≤ s.arcs.length := by
  simpa only [nnz,Transfer.neighbors,List.length_map,band] using
    (Transfer.total nd (fun e : Arc => s.rank e.1) id s.arcs)

end Scene

end

end NR53.Shell
