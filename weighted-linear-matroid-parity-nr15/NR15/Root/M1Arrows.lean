import NR15.Root.MkGraph

/-! Directed edges between the physical marks of reached components. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew NR53.Skew.Hubs Finset Matrix NR15.Run
namespace M1
open NR15.Root.Flag.Topology NR53.Front
variable {F H U : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {k l : H} {i j : Fin n} {x : Data F} {u : Desk F}
  {a b : ℕ}

def key (g : Guide E) (k : H) := (g.pin k).val

theorem key_lt (g : Guide E) (k : H) : key g k < n := (g.pin k).isLt

theorem key_eq : key g k = key g l ↔ E.together k l :=
  ⟨fun m => g.group.mp (Fin.ext m),fun h => congrArg Fin.val (g.group.mpr h)⟩

theorem rim_key (d : ¬E.dark k) (g : Guide E) : rim g (key g k) :=
  ⟨R.hub k,by rw [live,R.own]; exact d,by rw [Guide.point,R.own]; rfl⟩

theorem rim_line (h : line g a b) : rim g b ∧ a ≠ b ∧ a < n := by
  obtain ⟨i,j,m,rfl,rfl⟩ := h
  refine ⟨⟨j,fun w => m.2.2 ?_,rfl⟩,fun q => m.2.1 (Fin.ext q),(g.point i).isLt⟩
  exact E.silent _ w _ (g.member m.1)

theorem keys_order (p : InputOK R x) (z : Shows (x,u) g)
    (v : Path.ahead E k l) : ¬ Edge (table (x,u)) (key g k) (key g l) := by
  intro m
  rcases bright p z m with ⟨w,_⟩|⟨i,j,b,v₁,v₂⟩
  · exact (key_lt g k).ne w
  have a : g.point i = g.pin k := Fin.ext v₁
  have c : g.point j = g.pin l := Fin.ext v₂
  exact b.2.2 (v _ (Path.in_space b.1 a) j
    (Path.mem_scope.mpr (Path.marker.mp c)))

theorem order_keys (p : InputOK R x) (z : Shows (x,u) g)
    (w : ¬E.dark k) (v : key g k ≠ key g l)
    (e : ¬Edge (table (x,u)) (key g k) (key g l)) :
    Path.ahead E k l := by
  intro y b j m
  apply Path.vanish (g:=g) w j _ y b
  intro i a t
  have z' := (Path.marker (g:=g)).mpr (Path.mem_scope.mp m)
  by_contra u'
  apply e
  apply any_line p z
  refine ⟨i,j,⟨t,fun h => v ?_,u'⟩,congrArg Fin.val a,congrArg Fin.val z'⟩
  exact congrArg Fin.val (a.symm.trans (h.trans z'))

variable [DecidableEq H] {G : Finset H}

theorem finite_rim (d : Path.Heads E G) (v : Path.covers E G) :
    a ∈ G.image (key g) ↔ rim g a := by
  constructor
  · intro t
    obtain ⟨j,b,rfl⟩ := mem_image.mp t
    exact rim_key (d.bright _ b) g
  rintro ⟨i,w,rfl⟩
  obtain ⟨k,t,h⟩ := v _ w
  exact mem_image.mpr ⟨k,t,key_eq.mpr h⟩

theorem keys_injective (d : Path.Heads E G) : Set.InjOn (key g) G :=
  fun _ a _ b t => d.apart _ a _ b (key_eq.mp t)

theorem get_order (d : Path.Heads E G) (v : Path.covers E G)
    (p : InputOK R x) (z : Shows (x,u) g)
    {L : List H} (b : L.toFinset = G)
    (q : L.Nodup) (y : L.Pairwise (Path.ahead E)) :
    ∃ A : List ℕ, order (x,u) = Flow.Stack.repr 0 A.reverse ∧
      A.Nodup ∧ A.toFinset = G.image (key g) ∧
      A.Pairwise (fun i j => ¬Edge (table (x,u)) i j) := by
  have a : G.image (key g) ⊆ range (len (x,u)) := by
    intro i t
    obtain ⟨j,_,rfl⟩ := mem_image.mp t
    rw [mem_range,len,p.length]
    exact key_lt ..
  have w : (L.map (key g)).Nodup := q.map_on fun i t j w m =>
    keys_injective d (b ▸ List.mem_toFinset.mpr t) (b ▸ List.mem_toFinset.mpr w) m
  apply Access.sorted
  apply access (L.map (key g)) (by ext; simp [← b]) w a
  · intro i h
    rw [show len (x,u) = n from p.length]
    exact all_rim p z ((finite_rim d v).mp h)
  · intro i t j e
    rcases bright p z e with ⟨r,_⟩|b'
    · have m := mem_range.mp (a t)
      rw [len,p.length,r] at m
      exact (lt_irrefl _ m).elim
    obtain ⟨y,n,_⟩ := rim_line b'
    exact ⟨(finite_rim d v).mpr y,n⟩
  · intro j e
    rw [show len (x,u) = n from p.length] at e
    rcases bright p z e with ⟨_,h⟩|b'
    · exact (finite_rim d v).mpr h
    exact (lt_irrefl _ (rim_line b').2.2).elim
  rw [List.pairwise_map]
  exact y.imp (fun t => keys_order p z t)

end M1
end NR15.Root.Flag
