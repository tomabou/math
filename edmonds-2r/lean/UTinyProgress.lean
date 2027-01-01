import UTinyPlan

/-!
The finite tuple scans implement the small-support alternative. With no
scalar hit, the first exposed edge can be added by a shift on the same
three or fewer blocks. The larger grid is scanned only on that line.
-/
open RankTwo.Interaction Fintype
set_option autoImplicit false
namespace SymbolicRank.Uniform.ShortProbe

variable {I F : Type} [Field F] [DecidableEq I]

def scalar (p : Net I F) (g : Fin 42 → F) (a : Five I) :=
  (nodes (quint a)).Nodup ∧ p.ScalarTest (vector 0 g (quint a))

def edge (p : Net I F) (g : Fin 42 → F) (a : Directed I) :=
  (a.1 :: a.2.1 :: nodes (triple a.2.2)).Nodup ∧ p.H a.1 a.2.1 = 0 ∧
  p.EdgeTest a.1 a.2.1 (vector 0 g (triple a.2.2))

variable [Fintype I] {p : Net I F} {g : Fin 42 → F} {A : List I} {a : Directed I}

theorem no_scalar (ig : Function.Injective g) (miss : ∀ b, ¬ scalar p g b) :
    ¬ RankTwo.Interaction.Small A p.N := by
  rintro ⟨W,nd,_,short,nz⟩
  have big : 42 ≤ (Finset.univ.map (⟨g,ig⟩ : Fin 42 ↪ F)).card := by simp
  obtain ⟨x,gx,s⟩ := (Net.tiny_scalar big short).mp nz
  obtain ⟨l,el,ex⟩ := realize ig gx
  have short' : l.length ≤ 5 := by rw [← el,nodes,List.length_map] at short; exact short
  obtain ⟨b,eb⟩ := quint_onto l short'
  apply miss b
  unfold scalar
  rw [eb,el,ex]
  exact ⟨nd,s⟩

theorem no_edge (ig : Function.Injective g) (miss : ∀ b, ¬ edge p g b) :
    ¬ ∃ W i j, Exposure p.E A W i j ∧ W.length ≤ 3 := by
  rintro ⟨W,i,j,t,short⟩
  have big : 42 ≤ (Finset.univ.map (⟨g,ig⟩ : Fin 42 ↪ F)).card := by simp
  obtain ⟨x,gx,s⟩ := (Net.tiny_edge big short i j).mp t.found
  obtain ⟨l,el,ex⟩ := realize ig gx
  have short' : l.length ≤ 3 := by rw [← el,nodes,List.length_map] at short; exact short
  obtain ⟨b,eb⟩ := triple_onto l short'
  apply miss (i,j,b)
  simp only [edge,eb,el,ex]
  exact ⟨t.nd,not_ne_iff.mp (fun h => t.absent ((p.E_nil _ _).mpr h)),s⟩

theorem exhausted [Infinite F] (nd : A.Nodup) (act : p.Active)
    (ig : Function.Injective g) (s : ∀ b, ¬ scalar p g b)
    (e : ∀ b, ¬ edge p g b) : ¬ p.N (support A) :=
  fun h => (Net.alternative nd act h).elim (no_scalar ig s) (no_edge ig e)

theorem edge.line {q : ℕ} {l : Fin q → F} (h : edge p g a) (act : p.Active)
    (il : Function.Injective l) (large : Net.gridLimit I < q) :
    ∃ t, p.lineWin a.1 a.2.1 (l t • vector 0 g (triple a.2.2)) := by
  have big : Net.gridLimit I < (Finset.univ.map (⟨l,il⟩ : Fin q ↪ F)).card := by simpa using large
  obtain ⟨z,hz,guard,test⟩ := Net.edge_line big h.2.2
  obtain ⟨t,_,et⟩ := Finset.mem_map.mp hz
  change l t = z at et
  subst z
  exact ⟨t,test,fun b => ⟨test.1,(guard.1.1 b.1 (act.1 _)).2,
    (guard.1.2 b.1 (act.2 _)).2,fun nz => (guard.2 b nz).2⟩⟩

theorem edge.advance (h : edge p g a) (nd : A.Nodup) (all : ∀ i, i ∈ A)
    (ig : Function.Injective g) (s : ∀ b, ¬ scalar p g b)
    {t : F} (l : p.lineWin a.1 a.2.1 (t • vector 0 g (triple a.2.2))) :
    p.Advance A (t • vector 0 g (triple a.2.2)) := by
  rcases a with ⟨i,j,b⟩
  obtain ⟨nod,old,_⟩ := h
  have nw := (List.nodup_cons.mp (List.nodup_cons.mp nod).2).2
  have sw : nodes (triple b) ⊆ A := fun k _ => all k
  have zero : ¬ p.N (support (nodes (triple b))) :=
    fun nz => no_scalar ig s ⟨_,nw,sw,(triple_length b).trans (by decide),nz⟩
  have on' := (on g (triple b)).smul t
  refine ⟨on'.mono sw,l.1.1,p.vanishes zero on' l.1.1,
    ⟨fun a => (l.2 (a,a)).2.1,fun a => (l.2 (a,a)).2.2.1⟩,?_⟩
  apply Increase.drops _ nd
  constructor
  · intro a _ b _ _ nz
    exact (Net.E_nil _ _ _).mpr ((l.2 (a,b)).2.2.2 ((p.E_nil a b).mp nz))
  · have ne : i ≠ j := fun eq => (List.nodup_cons.mp nod).1 (by simp [eq])
    exact ⟨i,all i,j,all j,ne,by simp [old],(Net.E_nil _ _ _).mpr l.1.2⟩

end SymbolicRank.Uniform.ShortProbe
