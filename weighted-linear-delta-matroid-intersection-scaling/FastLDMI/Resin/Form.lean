import FastLDMI.Resin.Trail

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Resin
open Global.Finder Jet
noncomputable section

variable {V K : Type} [Field K] {i j h k : V} {x : V → K}
    {s : Slots V} {q : V → ℤ} {J : List V} {u : Record V K}
    {l m n a b : ℕ} {z y : Rod V K} {D E : List (Rod V K)}

variable {O : Layout V K} {e : Note V K} {W T : List (Note V K)}
    {R S : (V → K) → Prop}


structure Fits (O : Layout V K) (W : List (Note V K)) (z : Rod V K) : Prop where
  start : Has W z.start
  stop : Has W z.stop
  order : O.slots.height z.stop ≤ O.slots.height z.start
  left : alive O z.start
  right : alive O z.stop
  first : O.q z.start = O.price z.key
  last : O.q z.stop = O.price z.key
  scope : ∀ i, z.coeff i ≠ 0 → Has W i ∧ O.slots.height z.stop ≤ O.slots.height i ∧
    O.slots.height i ≤ O.slots.height z.start ∧ O.q i = O.price z.key

def precedes (O : Layout V K) (z y : Rod V K) :=
  O.slots.height y.start < O.slots.height z.stop ∧
    ∀ x, O.done y.start x → x z.stop = 0

structure Ready (O : Layout V K) (W : List (Note V K)) (D : List (Rod V K)) : Prop where
  good : ∀ z ∈ D, Fits O W z
  order : D.Pairwise (precedes O)
  response : ∀ i, Has W i → ∀ x, O.past i x → (O.done i x ↔ x i + value D (O.src x) i = 0)

structure Tip (K : Type) where
  key : ℕ
  factor : K

variable {r t : Tip K} {ξ : ℕ → K}

def Holds (O : Layout V K) (R : (V → K) → Prop) (a : ℕ) (r : Tip K) :=
  r.factor ≠ 0 → ∀ x, R x → O.src x r.key = r.factor * O.src x a

def carry (O : Layout V K) (r : Tip K) (D : List (Rod V K)) :=
  r.factor ≠ 0 →
    (∃ z E, D = z::E ∧ z.key = r.key) ∨
    ∀ z ∈ D, ∀ x, O.done z.start x → O.src x r.key = 0

theorem Fits.extend (v : Fits O W z) : Fits O (e::W) z :=
  { v with
    start := at_head.mpr (.inr v.start)
    stop := at_head.mpr (.inr v.stop)
    scope := fun i w => ⟨at_head.mpr (.inr (v.scope i w).1),(v.scope i w).2⟩ }

theorem Ready.extra (w : Ready O W D) (o : ¬Has W i) (ξ : ℕ → K) : value D ξ i = 0 := by
  unfold value
  refine List.sum_eq_zero ?_
  intro y n
  obtain ⟨z,d,rfl⟩ := List.mem_map.mp n
  rw [show z.coeff i = 0 from by_contra fun m => o ((w.good _ d).scope i m).1,zero_mul]

theorem Ready.line [Fintype V] [DecidableEq V]
    (w : Ready O W D) (j : ∀ i, Has W i → i ∉ J)
    (p : ∀ i, Has W i → ∀ x, through u i x → O.done i x)
    (g : ∀ i, Has W i → alive O i → active u i) :
    Line O.slots O.q u J D := by
  constructor
  · intro z d
    have v := w.good z d
    refine ⟨j _ v.start,j _ v.stop,v.order,g _ v.start v.left,g _ v.stop v.right,
      v.first.trans v.last.symm,?_⟩
    intro i _ y
    have h := (v.scope i y).2
    exact ⟨h.1,h.2.1,h.2.2.trans v.first.symm⟩
  refine List.Pairwise.imp_of_mem ?_ w.order
  intro x y _ b u
  exact ⟨u.1,fun t q => u.2 _ (p _ (w.good y b).start _ q)⟩


end
end FastLDMI.Resin
