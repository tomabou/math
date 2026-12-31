import Rank2.Internal.AuditRoads

/-! The avoidance plan in both phases is a fixed rectangular array.
Each entry uses one parent pointer at a statically fixed position, or
only the current root labels. Repetitions are intentional. Both passes
and the polynomial batch use precisely these same entries. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Audit.Lanes
open Expose.Play Audit.Play
open scoped Classical

variable {m : ℕ} {o x y r v i j : Fin m} {G : Roads m} {X : Set (Fin m)}
    {S : Schedule m}

structure Data (m : ℕ) where
  x : Fin m
  y : Fin m
  r : Fin m
  roads : Grow.Parent m
  net : Grow.Parent m
  tree : Grow.Parent m

def lane (d : Data m) (i : Fin m) : Fin 19 → Tag m :=
  ![.edge i i, .edge (d.roads i) i, .edge i (d.roads i),
    .arc d.x d.r (d.net i) i, .edge i d.r,
    .large (d.tree i) i, .large i (d.tree i),
    .edge (d.tree i) i, .edge i (d.tree i), .large d.y i,
    .edge d.x d.r, .edge d.y d.r, .large d.x d.y, .large d.y d.x,
    .edge i i, .edge i i, .edge i i, .edge i i, .edge i i]

def read (d : Data m) (p : Fin (19*m)) : Tag m :=
  let z : Fin 19 × Fin m := finProdFinEquiv.symm p
  lane d z.2 z.1

def Covers (d : Data m) (G : Roads m) (S : Schedule m) :=
  ∀ p ∈ guardList G S, ∃ j, read d j = p

def Has (d : Data m) (p : Tag m) := ∃ i j, lane d i j = p

theorem Has.read {d : Data m} {p : Tag m} (h : Has d p) : ∃ j, read d j = p := by
  obtain ⟨i,j,e⟩ := h
  exact ⟨finProdFinEquiv (j,i),by simpa only [Lanes.read,Equiv.symm_apply_apply] using e⟩

theorem link {p : Grow.Parent m} (h : (i,j) ∈ Grow.links p) : p j = i ∨ p i = j := by
  rcases (Grow.links_iff ..).mp h with e|e
  · exact Or.inl ((Grow.arc_iff ..).mp e).1
  · exact Or.inr ((Grow.arc_iff ..).mp e).1

theorem of_save (x y r : Fin m) (s : Recorded G o) {N T : Grow.Parent m}
    (h : ∀ p ∈ S, Has ⟨x,y,r,s.parent,N,T⟩ p) : Covers ⟨x,y,r,s.parent,N,T⟩ G S := by
  intro p hp
  apply Has.read
  simp only [guardList,Finset.mem_union] at hp
  rcases hp with (hp|hp)|hp
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨i,0,rfl⟩
  · obtain ⟨⟨i,j⟩,he,rfl⟩ := Finset.mem_image.mp hp
    rw [s.known] at he
    rcases link he with hh|hh
    · subst i; exact ⟨j,1,rfl⟩
    · subst j; exact ⟨i,2,rfl⟩
  exact h p hp

theorem net (y : Fin m) (s t : Grow.Parent m) {N : Net x r v} (a : Directed N)
    {p : Tag m} (hp : p ∈ N.schedule) : Has ⟨x,y,r,s,a.parent,t⟩ p := by
  obtain ⟨⟨i,j⟩,he,rfl⟩ := Finset.mem_image.mp hp
  rw [a.known] at he
  have h := ((Grow.arc_iff ..).mp he).1
  subst i
  exact ⟨j,3,rfl⟩

theorem crown (s : Recorded G o) (B : Crown x y r)
    (t : Recorded B.tree x) (a : Directed B.net) :
    Covers ⟨x,y,r,s.parent,a.parent,t.parent⟩ G B.save := by
  apply of_save x y r s
  intro p hp
  simp only [Crown.save,Finset.mem_union] at hp
  rcases hp with (h|h)|h
  · exact net y s.parent t.parent a h
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨i,4,rfl⟩
  obtain ⟨⟨i,j⟩,he,rfl⟩ := Finset.mem_image.mp h
  rw [t.known] at he
  rcases link he with hh|hh
  · subst i; exact ⟨j,5,rfl⟩
  · subst j; exact ⟨i,6,rfl⟩

theorem basin (s : Recorded G o) (B : Basin x y r)
    (t : Recorded B.tree x) (a : Directed B.net) :
    Covers ⟨x,y,r,s.parent,a.parent,t.parent⟩ G B.save := by
  apply of_save x y r s
  intro p hp
  simp only [Basin.save,Finset.mem_union] at hp
  rcases hp with ((h|h)|h)|h
  · exact net y s.parent t.parent a h
  · obtain ⟨⟨i,j⟩,he,rfl⟩ := Finset.mem_image.mp h
    rw [t.known] at he
    rcases link he with hh|hh
    · subst i; exact ⟨j,7,rfl⟩
    · subst j; exact ⟨i,8,rfl⟩
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨i,9,rfl⟩
  simp only [pivots,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨x,10,rfl⟩
  · exact ⟨x,11,rfl⟩
  · exact ⟨x,12,rfl⟩
  · exact ⟨x,13,rfl⟩

end Rank2.Audit.Lanes
