import FastLDMI.HI.Publish

/-!
# The timing argument for the newly folded odd piece

If an old label i lies after a newly exposed x, i had strictly greater
level. Its internal earlier neighbor suffices. For other new entrances
we use the reverse parent order. The only tie is broken in favor of
the retired entrance, so the active one cannot precede it.
-/
namespace FastLDMI.HI
open LDMI Finset
open scoped symmDiff

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] [Field K]
    {B C : Board T I R K} {d : ℕ}
    {a b c e f g i j u v x y : V T I R} {H X Y P Q : Finset (V T I R)}
    {τ : V T I R → V T I R}

structure Anchor (B C : Board T I R K) (H : Finset (V T I R)) (a x b : V T I R) : Prop where
  inside : b ∈ H
  assigned : b ∈ C.assigned
  earlier : C.rank a < C.rank b
  delay : C.rank (B.parent x) ≤ C.rank b
  edge : Edge C.matrix b x
  level : C.level b = B.level (B.parent x)
  bits : C.mask b = B.mask (B.parent x)

structure Redirect (B C : Board T I R K) (X Y H : Finset (V T I R))
    (a e f : V T I R) (τ : V T I R → V T I R) : Prop where
  gate : Gate C.matrix C.rank a e H
  contents : H.erase e ⊆ C.assigned
  parents : ∀ x ∈ X, Anchor B C H a x (τ (B.parent x))
  delay : ∀ i ∈ X, ∀ j ∈ X, B.height i < B.height j →
    C.rank (τ (B.parent i)) < C.rank (τ (B.parent j))
  tie : ∀ x ∈ X, x ∈ C.active → ∀ i ∈ X, i ≠ x → B.parent i = B.parent x → i = f
  tips : ∀ i ∈ Y, ∀ x ∈ X, C.rank i < C.rank x

namespace Publication
variable (h : Publication B C d u v X Y c f)
    (r : Redirect B C X Y H a e f τ)
include h r

theorem next_label (hx : x ∈ X) (act : x ∈ C.active) (hi : i ∈ X)
    (late : C.rank x < C.rank i) : B.height i < B.height x := by
  have k := h.levels _ hx
  have j := h.levels _ hi
  have pi := h.layout.old.live (h.layout.old.outer _ (h.heads hi)).parent
  have px := h.layout.old.live (h.layout.old.outer _ (h.heads hx)).parent
  by_contra! le
  have l := h.layout.old.order _ px _ pi le
  have ll : C.level i ≤ C.level x := by omega
  rcases le.eq_or_lt with eq|lt
  · have p := h.layout.old.ranks eq.symm
    have ne : i ≠ x := fun e => late.ne (congrArg C.rank e.symm)
    have t := r.tie _ hx act _ hi ne p
    subst i
    exact late.not_ge (h.layout.first hi hx ne.symm ll p).le
  exact late.not_ge (h.layout.reversed hi hx ll lt).le

theorem ontime (hx : x ∈ X) (act : x ∈ C.active) :
    Timely C.matrix C.rank (τ (B.parent x)) x H := by
  intro i hi late
  by_cases eq : i = e
  · rw [eq]
    exact ⟨a,r.gate.edge,(r.parents x hx).earlier⟩
  have lab := r.contents (mem_erase.mpr ⟨eq,hi⟩)
  rw [h.layout.assigned] at lab
  rcases mem_union.mp lab with m|m
  · rcases mem_union.mp m with l|l
    · obtain ⟨j,_,edge,low⟩ := h.older hx l late
      exact ⟨j,edge,low.trans_le (r.parents _ hx).delay⟩
    exact ⟨_,(r.parents _ l).edge,r.delay _ l _ hx (h.next_label r hx act l late)⟩
  exact False.elim (late.not_ge (r.tips _ m _ hx).le)

theorem reveal (hx : x ∈ X) (act : x ∈ C.active) :
    Reveal C.toFrame a (τ (B.parent x)) x u v H := by
  have p := r.parents _ hx
  have l := h.layout
  have lv := l.oldlevel _ (l.old.live h.contact.rhs)
  have lu := l.oldlevel _ (l.old.live h.contact.lhs)
  refine ⟨p.earlier,?_,h.swap.past hx,h.ontime r hx act,?_,?_⟩
  · by_contra! le
    have low := l.order (l.assignedX hx) p.assigned le
    rw [p.level] at low
    have := (l.old.outer _ (h.heads hx)).early
    have := h.levels x hx
    omega
  · change C.mask x = C.mask u ∆ C.mask v ∆ C.mask (τ (B.parent x))
    rw [h.marks _ hx,p.bits,l.oldmask _ (l.old.live h.contact.lhs),
      l.oldmask _ (l.old.live h.contact.rhs)]
  change C.level x + C.level (τ (B.parent x)) = C.level u + C.level v
  rw [p.level,lu,lv,h.contact.length,h.levels _ hx]

theorem high (hx : x ∈ X) :
    ∃ j ∈ H, j ∈ C.assigned ∧ Edge C.matrix j x ∧ C.level x + C.level j ≤ d := by
  have p := r.parents _ hx
  exact ⟨_,p.inside,p.assigned,p.edge,by rw [p.level,h.levels _ hx]⟩

end Publication
end FastLDMI.HI
