import GMP.Tree.Stamp

/-!
# From a finished traversal to the graphic search chart
-/

namespace GMP.Tree.Finished

open Finset

variable {n m : ℕ} {G : Instance (Fin n) (Fin m)} {s : Finset (Fin m)}
  {w : Stage n m} {a : Machine} {z : Array Row}

theorem count (h : Finished G (Instance.positions s) w a) : w.t.seen.card = n := by
  rw [show w.t.seen = univ from eq_univ_of_forall (fun x => (h.all x).1)]
  simp

theorem ranks (h : Finished G (Instance.positions s) w a) :
    ∃ rank : Fin n ≃ Fin n, ∀ x, (rank x).val = w.t.rank x := by
  let f : Fin n → Fin n := fun x => ⟨w.t.rank x,
    (h.sound.ord.bound x (h.all _).1).trans_eq h.count⟩
  have inj : Function.Injective f := fun x y eq =>
    h.sound.ord.inj x (h.all _).1 y (h.all _).1 (congrArg Fin.val eq)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),fun _ => rfl⟩

theorem kept (h : Finished G (Instance.positions s) w a)
    (p : Marked G s w a.rows (2*m) z) (x : Fin n) :
    row z (w.k x) = (true,w.t.span x) := by
  refine (p.kept _ ?_).trans (h.written.closed x (h.all x))
  intro e miss _ eq
  have mem := (h.sound.tickets.lookup_input (h.all x).1 eq.symm).2
  exact miss (h.exact ▸ mem)

theorem blank_at (h : Finished G (Instance.positions s) w a)
    (p : Marked G s w a.rows (2*m) z) (i : ℕ) (outside : i = 0 ∨ 2*m+n < i) :
    row z i = blank := by
  refine (p.kept i ?_).trans (h.written.rest i ?_)
  · intro e _ _
    have := inputId_bounds e
    omega
  · intro x hx
    have := h.sound.tickets.bounds hx.1
    omega

theorem inactive (h : Finished G (Instance.positions s) w a)
    (p : Marked G s w a.rows (2*m) z) (v : Fin n) (child : w.c v ≠ v) :
    row z (rootId m v) = blank := by
  refine (p.kept _ (fun e _ _ => input_ne_root e v)).trans (h.written.rest _ ?_)
  intro x hx eq
  obtain ⟨rx,id⟩ := h.sound.tickets.lookup_root hx.1 eq
  exact child (id ▸ rx)

theorem hit (h : Finished G (Instance.positions s) w a)
    (e : Edge m) (he : e ∈ Instance.positions s) : ∃ x, w.k x = inputId e := by
  obtain ⟨x,_,eq⟩ := h.sound.tickets.hit e (h.exact.symm ▸ he)
  exact ⟨x,eq⟩

theorem bound (h : Finished G (Instance.positions s) w a) (x : Fin n) :
    interval (w.t.span x) n := by
  have ans := h.sound.ord.final h.nil (h.all x).1
  rwa [h.count] at ans

theorem chart (h : Finished G (Instance.positions s) w a)
    (p : Marked G s w a.rows (2*m) z) : Nonempty (Chart G s z) := by
  obtain ⟨rank,hr⟩ := h.ranks
  let vertex := fun e he => Classical.choose (h.hit e he)
  have name (e) (he) : w.k (vertex e he) = inputId e :=
    Classical.choose_spec (h.hit e he)
  let cut := fun e => if he : e ∈ Instance.positions s then w.t.span (vertex e he) else (0,0)
  have cut_eq (e) (he : e ∈ Instance.positions s) :
      cut e = w.t.span (vertex e he) := dite_eq_left he
  have comps := h.sound.components
  rw [h.exact] at comps
  refine ⟨⟨w.c,comps,h.sound.colors.fixed,h.sound.colors.maximal,rank,cut,w.t.span,
    p.size,h.blank_at p _ (.inl rfl),fun _ hi => h.blank_at p _ (.inr hi),?_,?_,?_,
    h.inactive p,?_,fun x _ => h.bound x,?_,?_,?_⟩⟩
  · intro e he
    rw [cut_eq e he,← name e he]
    exact h.kept p _
  · intro e he
    rw [p.other e he (slot_lt e),hr,hr]
    rfl
  · intro x root
    rw [← h.sound.tickets.root x (h.all x).1 root,h.kept p]
  · intro e he
    rw [cut_eq e he]
    exact h.bound _
  · intro v root x
    rw [hr,← Tour.final_below h.nil]
    exact h.sound.colors.root_mem root (h.all _).1 (h.all _).1
  · intro e he v root
    rw [cut_eq e he,hr,← Tour.final_below h.nil]
    have child := (h.sound.tickets.lookup_input (h.all _).1 (name e he)).1
    exact h.sound.colors.excludes h.sound.ord child (h.all _).1 (h.all _).1 root
  · intro e he f hf
    rw [cut_eq e he,hr,hr,crosses,← Tour.final_below h.nil,← Tour.final_below h.nil]
    change splits G w.t (vertex e he) f ↔ e = f
    rw [h.sound.cut _ (h.all _).1 f (h.exact.symm ▸ hf),name e he]
    exact inputId_injective.eq_iff

end GMP.Tree.Finished
