import FastLDMI.Arms.Selection

/-! # Returning to the selected real pair mask

Only the final arm of a selected prefix has to be resolved. Its mask
is local to a single group. With this explicit interface the resolver
can be deferred until the ordinary search has finished.
-/
open Finset LDMI Sum Matrix
namespace FastLDMI.Polar.Layout
open FastLDMI.Arms Emit Bundle

variable {T I G K L : Type} [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I]
    [DecidableEq G] [Field K] [Fintype L] [DecidableEq L]
    {J : G → Type} (U : Layout T I G K)

def resolved (F : U.Ordered J) (a : Ranking G L J) (s : Finset L)
    (p : Masks T I L) :=
  ∀ x ∈ s, ∀ v, a.key (a.group x) v = some x →
    p x = ((F (a.group x)).support v).image Subtype.val

variable {U} {F : U.Ordered J} {a : Ranking G L J} {d : Finset L} {j : ∀ i, J i}
    {p : Masks T I L}

omit [Fintype L] [DecidableEq L] in
theorem resolved.paste_eq
    (r : U.resolved F a (a.toTrack.top d) p) (e : a.Encoded d j)
    (blank : ∀ i, (F i).support (a.blank i) = ∅) (v : Labels T I) :
    (∃ x ∈ a.toTrack.top d, v ∈ p x) ↔ v ∈ paste U.group (F.supports j) := by
  constructor
  · rintro ⟨x,m,k⟩
    rw [r x m _ ((e x).mp m)] at k
    obtain ⟨w,n,rfl⟩ := mem_image.mp k
    exact (mem_cut U.group (x := w)).mp (by rw [cut_paste];exact n)
  intro h
  let i := U.group v
  let w : Part U.group i := ⟨v,rfl⟩
  have k : w ∈ (F i).support (j i) := by
    have m := (mem_cut U.group (x := w)).mpr h
    rw [cut_paste] at m
    exact m
  cases q : a.key i (j i) with
  | none =>
    rw [show j i = a.blank i from a.distinct _ (q.trans (a.zero _).symm),blank] at k
    contradiction
  | some x =>
    have m := (e x).mpr (Ranking.chosen q)
    refine ⟨x,m,?_⟩
    rw [r x m _ ((e x).mp m),a.local_key _ _ _ q]
    exact mem_image.mpr ⟨w,k,rfl⟩

omit [Fintype L] [DecidableEq L] in
theorem resolved.decode_eq
    (r : U.resolved F a (a.toTrack.top d) p) (e : a.Encoded d j)
    (blank : ∀ i, (F i).support (a.blank i) = ∅) :
    Emit.decode p (a.toTrack.top d) = U.realSupport F j := by
  ext i
  simp only [Emit.decode,mem_filter,mem_univ,true_and,realSupport,unpack,
    mem_toLeft,mem_toRight]
  exact r.paste_eq e blank (inr (inl i))

variable [Fintype G] {S : Chart T I K} {t : Finset T} {A : Allowed U.group}
    {B : Mat (Axes T L) K}

theorem Layered.output (u : U.Layered S A F a B) (live : t ⊆ S.live)
    (r : Reg (a.toTrack.wire B) (axes t d))
    (m : ∀ e, d ⊆ e → Reg (a.toTrack.wire B) (axes t e) → e = d)
    (z : U.resolved F a (a.toTrack.top d) p)
    (blank : ∀ i, (F i).support (a.blank i) = ∅) :
    let b := Emit.decode p (a.toTrack.top d)
    S.tight t b ∧ U.allowed A b ∧
      (∀ x, S.tight t x → U.allowed A x → b ⊆ x → x = b) ∧
      (∀ n, U.cheap S A n → (∀ v, v ⊆ S.live → t ⊆ v → ∀ y, d ⊆ y →
          Reg (a.toTrack.wire B) (axes v y) → v = t) →
        ∀ x, b ⊆ x → S.exhaustedAt t x n) := by
  obtain ⟨j,e,q⟩ := u.real_maximum live r m
  exact (z.decode_eq e blank).symm ▸ q

end FastLDMI.Polar.Layout
