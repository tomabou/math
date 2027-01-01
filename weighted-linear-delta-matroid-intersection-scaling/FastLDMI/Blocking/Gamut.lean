import FastLDMI.Blocking.Spectrum

/-! Bounds on every local grade. At a proper shell they certify a
one-source sweep. At the root they give the even layered instance. -/
namespace FastLDMI.Blocking.Root
open LDMI Finset

structure Frame {U K : Type} [Field K] (G : Records U K) (S : Finset U) (d : ℕ) : Prop where
  even : G.D = 2*d
  external : Disjoint S G.E
  source : ∀ i ∈ S, G.g i = 0
  bottom : ∀ i ∈ G.E, 0 < G.g i

end FastLDMI.Blocking.Root

namespace FastLDMI.Blocking.Regions
open LDMI HI Finset Frozen
noncomputable section

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
  {F : Frozen T I R K} {d : ℕ} {t : Finset T} {s : Finset I}
  {P : Finset (Finset (V T I R))} {C D H : Finset (V T I R)}
  {x y i j : V T I R} {a : R} {b : I}

variable [Field K] [Fintype T] [Fintype I] [Fintype R] {M : Mat (Axes T I) K}
variable {u : Family T I R K}

open Layers

variable {U : Type} [DecidableEq U]
    {l : Ladder (V T I R) U} {p : Places U (V T I R)}
    {G : Records U K} {v : U → Word (V T I R) K} {claim : U → Finset I}
    {Q J : Finset U} {z : Option (V T I R → K)} {c : V T I R} {o : U}

    {m : U → U} {g : U → ℤ} {label : U → V T I R} {B : Stock T I R K}
    {h : ℤ} {k : ℕ} {i' j' y' : U}


namespace Blueprint
variable (r : Blueprint M F d P H u B l m g h label v claim)
include r


theorem range (s : l.Stage c k) :
    h ≤ base F d c ∧ base F d c + 2*(l.depth c:ℤ) ≤ 2*F.atCut d H - h := by
  have a := r.depth s.1
  have b : 0 < peak (packets d B c) := by rw [← a]; exact Nat.zero_lt_of_lt s.2
  rw [a]
  exact r.focus.interval r.bottom (r.here s.1) (r.available s.1)
    r.truth.toRows b (r.focus.positive (r.here s.1) b)

theorem visible (q : i' ∈ l.q.base) : h < g i' ∧ g i' ≤ 2*F.atCut d H - h := by
  rcases mem_union.mp q with m|m
  · obtain ⟨c,k,s,rfl⟩ := r.allX _ m
    obtain ⟨a,b⟩ := r.range s
    have := s.2
    rw [(r.entrance s).1]
    omega
  obtain ⟨c,k,s,n⟩ := r.exits m
  obtain ⟨a,b⟩ := r.range s
  have := s.2
  rw [(r.exit s n).1]
  omega

theorem interval (q : i' ∈ r.recordsOf.E) : h < g i' ∧ g i' ≤ 2*F.atCut d H - h := by
  rcases mem_union.mp q with m|m
  · exact r.visible m
  obtain ⟨x,k,rfl⟩ := mem_image.mp m
  have := r.balance k
  obtain ⟨a,b⟩ := r.visible k
  omega

theorem begins (ok : ExistsCut F H) (w : splits H a) :
    ∃ o, l.sources = {o} ∧ label o = tip a ∧ g o = F.level d (tip a) := by
  have b := r.origin
  rw [split_dais r.focus ok w] at b
  obtain ⟨o,m,e⟩ := b.onto _ (mem_singleton_self _)
  refine ⟨o,?_,e,?_⟩
  · ext x
    rw [mem_singleton]
    exact ⟨fun t => b.inj t m ((mem_singleton.mp (b.mem t)).trans e.symm),
      fun h => h.symm ▸ m⟩
  rw [(r.source m).1,← e]
  exact (r.focus.bottom_level r.bottom (r.origin.mem m)).symm

theorem capsule (ok : ExistsCut F H) (w : splits H a)
    (e : l.sources = {o}) (q : label o = tip a) {t : ℕ} (z : (t:ℤ) = F.atCut d H) :
    Capsule M F d P H u l ⟨label,leftOf⟩ r.recordsOf v claim a o t := by
  have m : o ∈ l.sources := by simp [e]
  have b := (r.source m).1
  have y := r.focus.bottom_level r.bottom (r.origin.mem m)
  rw [q] at y
  obtain ⟨n,k⟩ : 0 ≤ F.level d (tip a) ∧ F.level d (tip a) < F.atCut d H := by
    obtain ⟨_,a,rfl⟩ := ok
    exact r.focus.valid.on_shell a w
  refine ⟨r.station,ok,w,⟨by rw [e],?_⟩,?_,b.trans y.symm,z,r.grades⟩
  · simp [split_dais r.focus ok w,q]
  refine ⟨by change 2*F.atCut d H = _; rw [z],?_,?_,?_,?_,r.invol⟩
  · change 0 ≤ g o; omega
  · change g o < _; omega
  · intro i a
    exact b.trans_lt (r.interval a).1
  intro i j a
  rcases mem_union.mp (r.dye.position a) with m|m
  · exact .inl (mem_singleton.mp (e ▸ m))
  exact .inr m

omit r in
theorem frame (r : Blueprint M F d P univ u B l m g h label v claim) :
    Root.Frame r.recordsOf l.sources d := by
  have z : h = 0 := by
    rcases r.bottom with a|a
    · exact a.2
    exact False.elim (a.1.ne r.focus.valid rfl)
  exact ⟨by change 2*F.atCut d univ = _; rw [root_time r.focus.valid],
    r.external,fun _ m => (r.source m).1.trans z,
    fun _ q => z ▸ (r.interval q).1⟩

end Blueprint

end
end FastLDMI.Blocking.Regions
