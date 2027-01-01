import FastLDMI.HI.Assembly

/-!
# Transport through a change of labels alone
-/
namespace FastLDMI.HI
open LDMI Finset
variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] [Field K]
    {B C : Board T I R K} {d : ℕ}
    {a b c e f g i j u v x y z : V T I R} {H X Y P Q D L M : Finset (V T I R)}

namespace Layout
variable (l : Layout B C d X ∅ c f B.parent) (eq : C.matrix = B.matrix)
include l eq

theorem unaltered : Advance B C d := l.advance (mutation_refl l.old.alt eq)

theorem preserve (gate : Gate B.matrix B.rank a e H)
    (ha : a ∈ B.assigned) (lo : 2 * B.level a < d) : Gate C.matrix C.rank a e H := by
  have only : ∀ i ∈ H, ∀ j, Edge C.matrix j i → C.rank j ≤ C.rank a → j = a ∧ i = e := by
    intro i hi j hit le
    rw [eq] at hit
    have lab : j ∈ B.assigned := by
      by_contra bad
      apply ((l.unaltered eq).after ha lo _).not_ge le
      intro w
      rw [l.assigned,union_empty] at w
      exact l.high _ ((mem_union.mp w).resolve_left bad)
    exact gate.exactHit _ hi _ hit ((l.ranked lab ha).mp le)
  refine ⟨gate.entrance,by rw [eq]; exact gate.edge,?_,only⟩
  intro i hi j hit
  by_contra! lt
  exact lt.ne (congrArg C.rank (only _ hi _ hit lt.le).1)

theorem entry (he : e ∈ B.heads) : Gate C.matrix C.rank (B.parent e) e (B.block e) := by
  have o := l.old.outer _ he
  exact l.preserve eq o.link (l.old.live o.parent) o.early

theorem carry (sub : P ⊆ B.heads) : Pass B P C.toFrame d B.used id := by
  have adv := l.unaltered eq
  refine ⟨by simp,?_⟩
  intro i hi j hj active
  have head := sub hi
  have old := l.old.live (l.old.outer _ head).parent
  exact adv.route head (l.entry eq head) (fun _ m => adv.late head m)
    (l.oldlevel _ old) (l.oldmask _ old) hj active

theorem base (he : e ∈ B.heads) (mem : i ∈ B.block e) (active : i ∈ B.active) :
    ∃ S ⊆ B.block e, Trace C.toFrame d B.used (B.parent e) e i S :=
  (l.carry eq (singleton_subset_iff.mpr he)).localPath e (mem_singleton_self _) i mem active

theorem wing (he : e ∈ B.heads) (m : B.owner a = e) (path : Branch B a u P) :
    ∃ S ⊆ B.block e, Wing B d C.toFrame B.used id (B.parent e) e a u S P := by
  have room := l.old.home path.start
  have away := path.free l.old
  rw [m] at room away
  obtain ⟨S,sub,w⟩ := l.base eq he room path.start
  exact ⟨S,sub,path,l.carry eq path.heads,w,(B.separate away).mono_left sub,rfl⟩

end Layout
end FastLDMI.HI
