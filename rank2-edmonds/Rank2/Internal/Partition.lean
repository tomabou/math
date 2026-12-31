import Rank2.Internal.Access

/-! A connected active instance with local vanishing has a costed
quadratic decomposition into connected atomic instances. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut
open Forest (Tree)
open Bridge Prepared

variable {K : Type} [Field K] [DecidableEq K] {m d h k : ℕ}
    {a : Left m K} {b : Right m K} {C : Mid m K} {T : Tree (Support.all m)}
    {g : Gauge K} {z : Fin d → K} {zero : Fin m}

abbrev system (hl : Local a C b (Support.all m)) (ha : Active a b (Support.all m)) :=
  web (Rect.normal a C b) (alternates hl ha)

omit [DecidableEq K] in
theorem linked (hl : Local a C b (Support.all m)) (ha : Active a b (Support.all m))
    (hs : Safe T C b) (he : a = T.predicted C b) : Linked (system hl ha) Set.univ := by
  intro S _ hn ht
  obtain ⟨x,hx⟩ := hn
  obtain ⟨y,hy⟩ := ht
  obtain ⟨n,hp⟩ := Rect.connected T x y
  have hedge (i j) (hij : Rect.Edge T i j) : (system hl ha).edge i j := by
    have hh : hit a C b i j ≠ 0 := by rw [he]; exact hij.hit hs
    rw [(hl.framed ha).hit C rfl rfl] at hh
    exact hh
  suffices ∀ n i, Rect.Steps (Rect.Edge T) n i y → i ∈ S →
      Touch (system hl ha) S (Set.univ \ S) from this n x hp hx
  intro l
  induction l with
  | zero =>
    intro i hi hv
    rw [Rect.Steps] at hi
    exact False.elim (hy.2 (hi ▸ hv))
  | succ l ih =>
    rintro i ⟨j,hij,hj⟩ hv
    by_cases hm : j ∈ S
    · exact ih _ hj hm
    · exact ⟨i,hv,j,⟨trivial,hm⟩,hedge i j hij⟩

def partition (d : ℕ) (zero : Fin m) : Code (Prepared d m) (Family m) :=
  .seq (.pair .arg (Gate.matrix d m)) (family (Gate.cross d m) zero)

def partitionW (m : ℕ) := Gate.matrixW m + familyW m Gate.crossW
def partitionH (h : ℕ) := max (Gate.scaleH h) 12

theorem partition_ok (hp : Prepared.Valid g h z T a C b)
    (hl : Local a C b (Support.all m)) (ha : Active a b (Support.all m))
    (hs : Safe T C b) (he : a = T.predicted C b) (hz : zero.val = 0) :
    ∃ (p : Priority (system hl ha)), ∃ σ f l, p.root = zero ∧ Ordered p σ ∧ Leaves p f l ∧
      Cost g (partition d zero) (packet z T a C b) (((σ,p.parent),f),l)
        (partitionW m) (partitionH h) := by
  have hq := Gate.cross_ok hp (alternates hl ha)
  have hm := Gate.matrix_ok hp (alternates hl ha)
  obtain ⟨p,σ,f,l,hp',ho,hf,hc⟩ := hq.family (linked hl ha hs he) hz
  have ht := ((Cost.arg hq.low).pair hm).seq hc
  rw [Nat.zero_add] at ht
  exact ⟨p,σ,f,l,hp',ho,hf,ht.weaken le_rfl
    (max_le (max_le (le_max_left ..) (le_max_left ..)) le_rfl)⟩

omit [DecidableEq K] in
theorem vanishing (hl : Local a C b (Support.all m)) (ha : Active a b (Support.all m))
    {p : Priority (system hl ha)} {f l : Fin m → Fin m} (hs : Leaves p f l) :
    Vanishes a C b (Support.all m) 0 ↔
      ∀ x, selected p.root f l x → Vacant a C b (leaf p.parent f l x) := by
  have ht : Vacant a C b {p.root} := by
    apply hl.vanishes_pair (i := p.root) (j := p.root) rfl rfl
    simp
  have hh := hs.iff (composes hl ha) ht
  have he : included Set.univ = Support.all m := by ext; simp [Support.all]
  rwa [Vacant,he] at hh

end Rank2.Internal.Cut

