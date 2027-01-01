import FastLDMI.Audit.Sites.Fresh
import FastLDMI.TS2.Strip.Call

/-!
The strip solver starts with the full axis list. The recursive splitter
supplies the ordered coordinates for every child and every leaf.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

theorem whole [Fintype V] (d : Axis V) : d.indices = order d univ := by
  simp [order]

open TS2.Strip
variable {I : Type} [DecidableEq K] {p : Rig I V} {U : I → Finset V}
    {A : Bank I V K} {l : List V}

mutual
inductive MeshRows (p : Rig I V) (h : V → V) (B : Matrix V V K) (U : I → Finset V) :
    List V → Bank I V K → ℕ → Prop
  | empty : MeshRows p h B U [] (nilbank p.d V K).val (inspect+(nilbank p.d V K).time)
  | pair {i j} :
      MeshRows p h B U [i,j] (leaf K p.d i j U).val (inspect+(leaf K p.d i j U).time)
  | branch {s P L m t} : 2 < s.length → FreshRows h B p.l s P m →
      StemRows p h B U P L t →
      MeshRows p h B U s (p.finish B L).val (inspect+m+t+(p.finish B L).time)


inductive StemRows (p : Rig I V) (h : V → V) (B : Matrix V V K) (U : I → Finset V) :
    List (Label V K) → TS2.Strip.Work I V K → ℕ → Prop
  | nil : StemRows p h B U [] [] (steps [.read,.jump,.write])
  | cons {X A P L u v} : MeshRows p h B U X.rows A u → StemRows p h B U P L v →
      StemRows p h B U (X::P) ((X.site,A)::L) (step+u+v)


end

theorem mesh_pad (z : Mesh p h B U s A m) : MeshRows p h B U (order p.u s) A m := by
  refine Mesh.rec
    (motive_1 := fun s A m _ => MeshRows p h B U (order p.u s) A m)
    (motive_2 := fun P L m _ => ∀ Q, project Q = P → Named p.u Q → StemRows p h B U Q L m)
    ?_ ?_ ?_ ?_ ?_ z
  · dsimp only
    rw [show order p.u ∅ = [] by simp [order]]
    exact .empty
  · intro s i j _ e
    rw [e];exact .pair
  · intro s P L m t b e _ ih
    obtain ⟨Q,v,rfl,w⟩ := (fresh_iff rfl).mp e
    exact .branch (by simpa using b) v (ih _ rfl w)
  · intro Q e _
    obtain rfl : Q = [] := by simpa [project] using e
    exact .nil
  intro X A P L u v _ _ x y Q e q
  cases Q with
  | nil => simp [project] at e
  | cons Y Q =>
    simp only [project,List.map_cons,List.cons.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    obtain ⟨b,c⟩ := Named.cons.mp q
    have k : Y.rows = order p.u Y.site.zone := b
    rw [← k] at x
    exact .cons x (y _ rfl c)

theorem mesh_drop (z : MeshRows p h B U l A m) : Ready p.u l →
    Mesh p h B U l.toFinset A m := by
  refine MeshRows.rec
    (motive_1 := fun l A m _ => Ready p.u l → Mesh p h B U l.toFinset A m)
    (motive_2 := fun Q L m _ => Named p.u Q → Stem p h B U (project Q) L m)
    ?_ ?_ ?_ ?_ ?_ z
  · intro _
    rw [List.toFinset_nil]
    exact .empty
  · intro i j v
    exact .pair (by rw [← v.len];rfl) v.symm
  · intro l P L m t b q _ ih v
    obtain ⟨a,e⟩ := q.exact v
    exact .branch (v.len ▸ b) a (ih e)
  · intro _;exact .nil
  intro X A P L u v _ _ x y q
  obtain ⟨a,e⟩ := Named.cons.mp q
  exact .cons (x a) (y e)

theorem mesh_iff (v : l = order p.u s) : Mesh p h B U s A m ↔ MeshRows p h B U l A m := by
  subst l
  exact ⟨mesh_pad,fun z => by simpa using mesh_drop z (ready p.u s)⟩

theorem strip_iff [Fintype V] :
    procedure p h B U univ A m ↔ MeshRows p h B U p.u.indices A m := mesh_iff (whole _)

end FastLDMI.Audit.Sites
