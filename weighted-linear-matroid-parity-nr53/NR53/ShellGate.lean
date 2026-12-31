import NR53.SweepHits
import NR53.ShellUpper

/-! An upper terminal uses one lower witness per reachable port. Its column graph is projected only for the final query. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Shell
open Reel NR53.Topology UMP.Shell UMP.Shell.Chain UMP.Shell.Chain.Probe
open UMP.Shell.Chain.Probe.Sweep UMP.Shell.TreeTransfer
variable {F X : Type} [Field F] [DecidableEq F] {m p k n h f : ℕ}
open NR53.Transfer NR53.Shell.Scene UMP.Shell.TreeTransfer.Twins
open UMP.Shell.TreeBasis

section

structure Gate (F : Type) [Field F] where
  s : Scene F
  n : ℕ
  l : LayerEdges s.m

namespace Gate
variable (g : Gate F)

def loc := g.s.localAt (g.s.front g.n)
def on (i : ℕ) := (g.loc i).isSome
def color (i : ℕ) (_ : Unit) : F := if g.on i then 1 else 0
def band := g.s.band (g.s.p+g.n)
def pairs := g.band.filter (fun p => decide (g.s.grid p.1 p.2 ≠ 0))
def matrix (i j : ℕ) : F := if (i,j) ∈ g.band then g.s.grid i j else 0
def cols := (positions g.s.m).map g.s.port
def graph := published g.s.port (Transfer.initial g.l)
def link : Transfer.Link :=
  ⟨Unit,g.s.V,ℕ,id,fun _ => 0,addr,Function.injective_id,g.s.port,
   g.s.key,fun _ => rfl,Transfer.initial g.l⟩

theorem active (i : ℕ) : g.on i = true ↔ Beta.Live g.color i := by
  simp [Beta.Live,color]

def entries : Entries F :=
  ⟨ℕ,ℕ,Unit,id,id,Function.injective_id,Function.injective_id,g.matrix,g.color,g.on,
   g.active,g.pairs,(g.s.unique.filter _).filter _,by
     intro i j
     simp only [pairs,List.mem_filter,decide_eq_true_eq,matrix]
     split <;> simp_all⟩

omit [DecidableEq F] in
theorem arc {i j : ℕ} :
    tree g.graph i j ↔ i ≠ j ∧ ∃ x y, tree g.l x y ∧ g.s.port x = i ∧ g.s.port y = j := by
  rw [graph,published_iff,Transfer.initial_eq]
  rfl

def net : Net F :=
  ⟨g.entries,g.graph,g.cols,by
    intro i j e
    obtain ⟨_,x,y,_,h,_⟩ := g.arc.mp e
    exact List.mem_map.mpr ⟨x,allPositions x,h⟩⟩

omit [DecidableEq F] in
theorem cell (x : g.s.V) (z : Trail g.s.m) (m : g.s.Route g.n z) :
    g.matrix (g.s.port z.1) (g.s.port x) = g.s.M z.1 x := by
  unfold matrix
  rw [g.s.token]
  split
  · rfl
  · rename_i h
    exact (by_contra fun b => h (g.s.cell m.grade (Ne.symm b)))

theorem atPort (i : ℕ) :
    g.on i = true ↔ ∃ z, g.loc i = some z := Option.isSome_iff_exists

theorem seen {x : g.s.V} (hx : g.s.seen g.n x) : g.on (g.s.port x) = true := by
  obtain ⟨z,e⟩ := (g.s.reached g.n).all x hx
  exact (g.atPort _).mpr (filled (allPositions x) e)

end Gate

end

/-! Each terminal sample is lifted to an actual reachable row and an oriented edge of the saved physical graph. -/
namespace Gate
variable (g : Gate F)

section

abbrev Pick (m : ℕ) := (Point m × Point m) × Trail m
def trials : List Transfer.Mark := g.net.tests

def linkAt (p : Arc) := Twins.restore g.s.port (Transfer.initial g.l) p

def reconstruct (v : Transfer.Mark) : Option (Pick g.s.m) :=
  (g.linkAt v.1).bind fun e => (g.loc v.2).map fun z => ((e.i,e.j),z)

def probes := g.trials.filterMap g.reconstruct

theorem trial_bound : g.trials.length ≤ 2*g.s.size := by
  have x : g.cols.length = g.s.size := by rw [cols,List.length_map,Shell.size];rfl
  rw [← x]
  exact g.net.tests_length

theorem hits (v : Transfer.Mark) (h : v ∈ g.trials) :
    tree g.graph v.1.1 v.1.2 ∧ g.on v.2 = true := by
  refine ⟨g.net.tests_edge h,?_⟩
  change v ∈ g.net.tests at h
  obtain ⟨u,_,e⟩ := List.mem_map.mp h
  subst v
  exact (g.active _).mpr (u.2 : g.net.Row).property

omit [DecidableEq F] in
theorem original {p : Arc} (m : tree g.graph p.1 p.2) :
    ∃ e, g.linkAt p = some e ∧ tree g.l e.i e.j ∧ g.s.port e.i = p.1 ∧ g.s.port e.j = p.2 := by
  obtain ⟨v,mv,q,x,y⟩ := restore_spec (slot := g.s.port) (l := Transfer.initial g.l) m
  refine ⟨v,q,?_,x,y⟩
  have vm : v ∈ oriented (Transfer.initial g.l) := by
    rcases List.mem_append.mp mv with a|a
    · exact List.mem_append_left _ (List.mem_filter.mp a).1
    obtain ⟨w,h,rfl⟩ := List.mem_map.mp a
    exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mp h).1)
  rw [← Transfer.initial_eq g.l,oriented_iff]
  exact ⟨v,vm,rfl,rfl⟩

theorem lift (v : Transfer.Mark) (h : v ∈ g.trials) :
    ∃ z, g.reconstruct v = some z ∧ tree g.l z.1.1 z.1.2 ∧ g.s.Route g.n z.2 ∧
      g.s.port z.1.1 = v.1.1 ∧ g.s.port z.1.2 = v.1.2 ∧ g.s.port z.2.1 = v.2 := by
  obtain ⟨a,b⟩ := g.hits v h
  obtain ⟨e,c,d,x,y⟩ := g.original (p := v.1) a
  obtain ⟨w,hw⟩ := (g.atPort _).mp b
  obtain ⟨r,i⟩ := g.s.localHit (g.s.reached g.n) hw
  exact ⟨((e.i,e.j),w),by rw [reconstruct,c,hw];rfl,d,r,x,y,i⟩

theorem genuine {z : Pick g.s.m} (m : z ∈ g.probes) :
    tree g.l z.1.1 z.1.2 ∧ g.s.Route g.n z.2 := by
  obtain ⟨v,h,a⟩ := List.mem_filterMap.mp m
  obtain ⟨w,b,u,r,_⟩ := g.lift v h
  have := Option.some.inj (b.symm.trans a)
  subst z
  exact ⟨u,r⟩

theorem cap : g.probes.length ≤ 2*g.s.size :=
  (List.length_filterMap_le _ _).trans g.trial_bound

end

/-! Completeness at a terminal. Any scalar test distinguishing an original edge also distinguishes one of the saved physical probes. -/
section
variable {E : Type} [AddCommGroup E] [Module F E] {v : g.s.V → E}
    {β : E →ₗ[F] F} {b : ℕ → F}

theorem measured (u x y : g.s.V) (r : g.s.seen g.n u)
    (px : β (v x) = b (g.s.port x)) (py : β (v y) = b (g.s.port y)) :
    β (direction g.s.M v u x y) =
      -UMP.Restore.minor b (g.matrix (g.s.port u)) (g.s.port x) (g.s.port y) := by
  obtain ⟨z,m⟩ := (g.s.reached _).all _ r
  obtain ⟨eq,h⟩ := (g.s.reached _).good _ _ m
  subst u
  rw [direction,map_sub,map_smul,map_smul,px,py,UMP.Restore.minor,g.cell x z h,g.cell y z h]
  simp only [smul_eq_mul]
  ring

def value (v : g.s.V → E) (q : Pick g.s.m) :=
  direction g.s.M v q.2.1 q.1.1 q.1.2

theorem detects (compat : ∀ x y, tree g.l x y → β (v x) = b (g.s.port x))
    {u x y : g.s.V} (r : g.s.seen g.n u) (e : tree g.l x y)
    (nz : β (direction g.s.M v u x y) ≠ 0) :
    ∃ z ∈ g.probes, β (g.value v z) ≠ 0 := by
  rw [g.measured _ _ _ r (compat x y e) (compat y x (Or.symm e)),neg_ne_zero] at nz
  have neq : g.s.port x ≠ g.s.port y := by
    intro h
    exact nz (by rw [h,UMP.Restore.minor,sub_self])
  have edge := (g.arc (i := g.s.port x) (j := g.s.port y)).mpr ⟨neq,x,y,e,rfl,rfl⟩
  have hit : UMP.Shell.Bridge.Hit (tree g.graph)
      (Beta.restrict g.matrix id g.color) b :=
    ⟨⟨g.s.port u,(g.active _).mp (g.seen r)⟩,g.s.port x,g.s.port y,edge,nz⟩
  obtain ⟨a,m,w⟩ := g.net.tests_complete (u := b) hit
  obtain ⟨z,h,ed,ro,i,j,k⟩ := g.lift a m
  refine ⟨z,List.mem_filterMap.mpr ⟨a,m,h⟩,?_⟩
  rw [value,g.measured _ _ _ ro.hits (compat _ _ ed) (compat _ _ (Or.symm ed)),
    neg_ne_zero,i,j,k]
  exact w

end

end Gate

end NR53.Shell
