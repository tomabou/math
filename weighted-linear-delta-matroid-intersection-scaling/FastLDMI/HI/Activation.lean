import FastLDMI.HI.Window

/-!
# Effects of a mutation on the remaining scan

A newly active label lies after the current row. At any contact with
an assigned endpoint its level sum is at least the current round.
-/
namespace FastLDMI.HI
open LDMI Finset

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] [Field K]
    {B C : Board T I R K} {d lo : ℕ}
    {e a i x y c f g u v : V T I R} {H P Q X Y : Finset (V T I R)}
    {τ : V T I R → V T I R} {k : I} {j : R}

structure Activated (B C : Board T I R K) (d : ℕ) (u : V T I R) : Prop where
  row : u ∈ B.active
  later : ∀ x ∈ C.active, x ∉ B.active → C.rank u < C.rank x
  high : ∀ x ∈ C.active, x ∉ B.active → d < 2 * C.level x
  sum : ∀ x ∈ C.active, x ∉ B.active → ∀ y ∈ C.assigned, Edge C.matrix x y →
    d ≤ C.level x + C.level y

theorem Visit.activated (h : Visit B d k c g u) (fresh : j ∉ B.used) :
    Activated B (B.openDouble d k j c g u) d c := by
  let C := B.openDouble d k j c g u
  have r := h.double_raised fresh
  have only : ∀ x ∈ C.active, x ∉ B.active → x = u :=
    fun _ act n => mem_singleton.mp ((mem_union.mp act).resolve_left n)
  have mem : u ∈ ({g,u} : Finset (V T I R)) := by simp
  refine ⟨h.live,fun x m n => ?_,fun x m n => ?_,?_⟩
  · rw [only _ m n]; exact r.later.trans (r.bound mem)
  · rw [only _ m n,h.double_step mem,h.odd]; omega
  intro x m n y lab hit
  rw [only _ m n] at hit ⊢
  have le : C.rank c < C.rank y := by
    by_cases ne : y = tip j
    · rw [ne]; exact r.later
    exact r.later.trans (r.strict mem (r.patch.alt.flip hit) ne)
  have l := r.layout.order (r.layout.assignedOld r.assigned) lab le.le
  rw [r.layout.oldlevel _ r.assigned] at l
  rw [h.double_step mem]
  have := h.odd
  omega

theorem Publication.activated (p : Publication B C d u v X Y c f)
    (r : Redirect B C X Y H a e f τ)
    (gate : ∀ x ∈ X, Gate C.matrix C.rank (τ (B.parent x)) x (B.block x))
    (fresh : ∀ x ∈ C.active, x ∉ B.active → x ∈ X) : Activated B C d u := by
  refine ⟨p.contact.lhs,fun _ m n => p.past (fresh _ m n),?_,?_⟩
  · intro x m n
    have hx := fresh _ m n
    have := (p.layout.old.outer _ (p.heads hx)).early
    have := p.levels _ hx
    omega
  intro x m n y lab hit
  have hx := fresh _ m n
  have pa := r.parents _ hx
  have q := gate _ hx
  have l := p.layout.order pa.assigned lab
    (q.limit _ q.entrance _ (p.matrix.alt.flip hit))
  rw [pa.level] at l
  have := p.levels _ hx
  omega

theorem Joint.flat_active (h : Joint B d u v c g P Q) (ne : c ≠ g)
    (small : ∀ x, B.rank x < Fintype.card (V T I R)) :
    Activated B (B.coalesce d u v c (P ∪ Q)) d u :=
  (h.flat_publication ne small).activated (h.flat_redirect ne small)
    (fun _ m => (h.flat_layout ne small).entry rfl (h.heads m))
    (fun _ m n => (mem_union.mp m).resolve_left n)

theorem Joint.tie_active (h : Joint B d u v c c P Q) (fresh : j ∉ B.used)
    (hf : f ∈ P) (pf : B.parent f = c) (small : ∀ x, B.rank x < Fintype.card (V T I R)) :
    Activated B (B.attach d u v c f (P ∪ Q) j) d u :=
  (h.tie_publication fresh hf pf small).activated (h.tie_redirect fresh hf pf small)
    (fun _ m => h.shifted_gate (h.tie_raised fresh hf pf small) m)
    (fun _ m n => mem_of_mem_erase ((mem_union.mp m).resolve_left n))

end FastLDMI.HI
