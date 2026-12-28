import GMP.Time.Search.PairPort

/-!
# Exactly which parent links must change

The test uses just a seed, one member of the roll and that member's
old port. A token is selected precisely when it is still exposed and
will lie inside the new cut. All already installed links survive.
-/

namespace GMP.Search.Cuts.Family

open GMP.Graphic UMP.HI

variable {V : Type} {t w : State V Bit} {f : Family V} {p : Token V}
  {x z b : V} {xs : List V} {i j : ℕ}

def Hit (f : Family V) (b : V) (xs : List V) (p : Token V) :=
  p ≠ .raw b ∧ ∃ x ∈ b::xs, f.At x p

noncomputable def Links (f : Family V) (b : V) (xs : List V) : Token V → Option ℕ := by
  classical
  exact fun p => if p = .wall f.size then none else
    if f.Hit b xs p then some f.size else f.parent p

variable [DecidableEq V]

noncomputable def add (f : Family V) (b : V) (xs : List V) (v : Wall V) : Family V :=
  ⟨f.size + 1,Function.update f.row f.size v,
    Function.update f.port b (some (.wall f.size)),f.Links b xs⟩

variable {v : Wall V}

theorem new_row (f : Family V) (b : V) (xs : List V) (v : Wall V) :
    (f.add b xs v).row f.size = v := by simp [add]

theorem old_row (hi : i < f.size) (b : V) (xs : List V) (v : Wall V) :
    (f.add b xs v).row i = f.row i := by simp [add,hi.ne]

theorem new_port (f : Family V) (b : V) (xs : List V) (v : Wall V) :
    (f.add b xs v).port b = some (.wall f.size) := by simp [add]

theorem old_port (ne : x ≠ b) (f : Family V) (xs : List V) (v : Wall V) :
    (f.add b xs v).port x = f.port x := by simp [add,ne]

omit [DecidableEq V] in
theorem old_ne (on : f.active p) : p ≠ .wall f.size := by
  rintro rfl
  exact Nat.lt_irrefl _ on

theorem new_parent (f : Family V) (b : V) (xs : List V) (v : Wall V) :
    (f.add b xs v).parent (.wall f.size) = none := by simp [add,Links]

theorem parents_hit (on : f.active p) (hit : f.Hit b xs p) (v : Wall V) :
    (f.add b xs v).parent p = some f.size := by simp [add,Links,old_ne on,hit]

theorem parents_out (on : f.active p) (out : ¬f.Hit b xs p) (v : Wall V) :
    (f.add b xs v).parent p = f.parent p := by simp [add,Links,old_ne on,out]

theorem old_support (on : f.active p) (b : V) (xs : List V) (v : Wall V) :
    (f.add b xs v).support p = f.support p := by
  cases p with
  | raw => rfl
  | wall i => rw [support,old_row on]; rfl

theorem active_in (on : f.active p) (b : V) (xs : List V) (v : Wall V) :
    (f.add b xs v).active p := by
  cases p with
  | raw => trivial
  | wall => exact Nat.lt_succ_of_lt on

theorem active_out (on : (f.add b xs v).active p) :
    f.active p ∨ p = .wall f.size := by
  cases p with
  | raw => exact .inl True.intro
  | wall i => exact (Nat.lt_succ_iff_lt_or_eq.mp on).imp_right (congrArg Token.wall)

def forming [Fintype V] (w : State V Bit) (b y : V) (k : ℕ) : Wall V :=
  ⟨region w b,b,y,k⟩

variable [Fintype V] (a : Sound f t) (u : Transfer t w b xs)
include a u

theorem from_hit (hit : f.Hit b xs p) :
    f.active p ∧ f.parent p = none ∧ f.support p ⊆ region w b := by
  obtain ⟨ne,x,mem,atX⟩ := hit
  have old := u.names _ mem
  obtain ⟨on,loose,_⟩ := a.loose old atX
  refine ⟨on,loose,?_⟩
  rcases atX with rfl|e
  · have y := (List.mem_cons.mp mem).resolve_left (fun h => ne (congrArg Token.raw h))
    exact Finset.singleton_subset_iff.mpr (u.contains y)
  rw [(a.endpoint _ old _ e).2.2]
  exact u.absorb old mem

theorem to_hit (on : f.active p) (loose : f.parent p = none)
    (sub : f.support p ⊆ region w b) : f.Hit b xs p := by
  obtain ⟨x,old,atX⟩ := a.all p on loose
  obtain ⟨z,mem⟩ := a.nonempty on
  have same := (a.loose old atX).2.2 _ mem
  have new := (mem_region.mp (sub mem)).1
  refine ⟨?_,x,by rw [← same]; exact (u.into z).mp new,atX⟩
  rintro rfl
  exact (mem_region.mp (sub (Finset.mem_singleton_self _))).2 rfl

theorem no_hit (hz : z ∉ b::xs) (old : t.block z = z) (atZ : f.At z p) :
    ¬ f.Hit b xs p := by
  intro hit
  obtain ⟨on,_,sub⟩ := from_hit a u hit
  obtain ⟨x,mem⟩ := a.nonempty on
  have hx := (a.loose old atZ).2.2 _ mem
  apply hz
  rw [← hx]
  exact (u.into _).mp (mem_region.mp (sub mem)).1

end GMP.Search.Cuts.Family
