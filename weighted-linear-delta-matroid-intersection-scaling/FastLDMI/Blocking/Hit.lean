import FastLDMI.Blocking.Wires
import FastLDMI.Blocking.Rejected

/-!
For each nonzero column of a row keep the first incident edge with a
successful active pivot. One successful column suffices to retain a live
neighbour of a dead vertex. Extra successes are bounded by the row size.
-/

namespace FastLDMI.Blocking.Forest
open Root Sparse Finset

variable {X I W K : Type} [Field K] [DecidableEq K]
    {A : I → Prop} {B : I → X → K} {L : List (Branch X W)}
    {S : List (Note X I W)} {R : Refs X I W}
    {i j : I} {x y : X} {w : Wire X I W}

def hit (B : I → X → K) (R : Refs X I W) (i : I) (x : X) : Option (Wire X I W) :=
  match (R x).find? (possible B i) with
  | none => none
  | some e => (winner B i e).map (fun j => ((i,j),original e))

def hits (B : I → X → K) (R : Refs X I W) (i : I) (U : List X) :=
  U.filterMap (hit B R i)

theorem hit_sound (h : Labelled A B L S) (q : References A B S R) (e : hit B R i x = some w) :
    Pointed B L w ∧ w.1.1 = i ∧ A w.1.2 := by
  unfold hit at e
  cases a : (R x).find? (possible B i) with
  | none => simp [a] at e
  | some f =>
    have u := q.sub x |>.subset (List.mem_of_find?_eq_some a)
    rw [a] at e
    simp only [Option.map_eq_some_iff] at e
    obtain ⟨j,b,rfl⟩ := e
    obtain ⟨k,d⟩ := winner_spec b
    exact ⟨⟨by rw [← h.projects]; exact List.mem_map.mpr ⟨_,u,rfl⟩,d⟩,
      rfl,((h.basis _ u).member k).1⟩

theorem hits_sound (h : Labelled A B L S) (q : References A B S R) (i : I) (U : List X) :
    Sound B L (hits B R i U) := by
  intro w hw
  obtain ⟨x,_,e⟩ := List.mem_filterMap.mp hw
  exact (hit_sound h q e).1

theorem exposed_hit (h : Labelled A B L S) (q : References A B S R) (hj : A j)
    (e : plies B (arcs L) i j) : ∃ x, B i x ≠ 0 ∧ ∃ w, hit B R i x = some w := by
  rw [← h.graph] at e
  obtain ⟨x,y,⟨f,hf,k⟩,d⟩ := e
  have nz : minor B i j f.1.1 f.1.2 ≠ 0 := by
    rcases k with eq|eq
    · rw [eq]; exact d
    rw [eq]; exact minor_swap d
  have good := (possible_iff (h.basis _ hf) i).mpr ⟨j,hj,nz⟩
  have u : ∃ x, B i x ≠ 0 ∧ Names A B x f := by
    by_cases a : B i f.1.1 * B j f.1.2 = 0
    · have b : B i f.1.2 * B j f.1.1 ≠ 0 :=
        fun v => nz (by simp [minor,cross,pairAt,a,v])
      exact ⟨_,left_ne_zero_of_mul b,.inr ⟨rfl,j,hj,right_ne_zero_of_mul b⟩⟩
    exact ⟨_,left_ne_zero_of_mul a,.inl ⟨rfl,j,hj,right_ne_zero_of_mul a⟩⟩
  obtain ⟨x,ax,t⟩ := u
  have g := (q.name _ _).mpr ⟨hf,t⟩
  have z := List.find?_isSome.mpr ⟨f,g,good⟩
  obtain ⟨a,fa⟩ := Option.isSome_iff_exists.mp z
  have hv := List.find?_some fa
  unfold possible at hv
  obtain ⟨r,p⟩ := Option.isSome_iff_exists.mp hv
  exact ⟨x,ax,((i,r),original a),by simp [hit,fa,p]⟩

theorem hits_cover (h : Labelled A B L S) (q : References A B S R)
    {U : List X} (support : ∀ x, x ∈ U ↔ B i x ≠ 0) (hj : A j)
    (e : plies B (arcs L) i j) :
    ∃ w ∈ hits B R i U, w.1.1 = i ∧ A w.1.2 := by
  obtain ⟨x,nz,w,u⟩ := exposed_hit h q hj e
  exact ⟨w,List.mem_filterMap.mpr ⟨x,(support _).mpr nz,u⟩,(hit_sound h q u).2⟩

end FastLDMI.Blocking.Forest
