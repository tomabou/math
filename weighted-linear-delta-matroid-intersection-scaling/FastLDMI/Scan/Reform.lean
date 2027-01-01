import FastLDMI.Scan.Valid

/-!
# Changing the partition without confirming a new direction
-/
open Finset Matrix
open scoped Matrix

namespace FastLDMI.Scan.State
open Star
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {D : Data V K} {M : Model D} {s : State V K} {i j k : V}
  {f : V → V} {g : V → Kind}

def retag (s : State V K) (f : V → V) (g : V → Kind) := { s with tag := f, kind := g }

structure Reform (M : Model D) (s : State V K) (f : V → V) (g : V → Kind) : Prop where
  mono : ∀ {i j}, s.tag i = s.tag j → f i = f j
  fix : ∀ i, f (f i) = f i
  off : ∀ {i}, g (f i) = .off → f i = D.hub i
  pin : ∀ {i}, g (f i) = .pin → f i ≠ D.hub i ∧ s.row D (s.first (f i)) (D.hub i) = 0
  alone : ∀ {i}, g (f i) = .pin → D.hub (f i) = D.hub i
  retain : ∀ {i}, s.mode i = .full → g (f i) = .full
  link : ∀ {i j}, f i = f j → M.near i j
  hot : ∀ {i}, g (f i) = .full → M.hot i
  seen : ∀ {i}, g (f i) ≠ .off → s.seen (f i) = true
  free : ∀ {i}, s.free D i → (s.retag f g).free D i
  old : ∀ {i}, s.active i → s.rank (s.first (f i)) ≤ s.born i

theorem Valid.reform (h : s.Valid M) (r : s.Reform M f g) : (s.retag f g).Valid M := by
  refine ⟨h.facts,
    ⟨h.book.bound,h.book.unique,h.book.recorded,h.book.exists_at,h.book.contact,h.book.early⟩,
    ⟨r.fix,fun i => r.mono (h.shape.star i),r.off,r.pin,r.alone,fun e => h.shape.unmoved (mt r.retain e)⟩,r.link,r.hot,r.seen,
    fun q => r.free (h.eligible q),fun q => lt_of_le_of_lt (r.old (h.eligible q).active)
      (h.before q),fun q => r.mono (h.local_col q),h.later,h.sound,?_⟩
  intro i a q x out
  apply h.orth q x
  cases a
  · trivial
  · exact fun k => out (r.mono k)

theorem free.ne (h : s.Shape D) (e : s.free D i) : s.tag i ≠ i := by
  rcases e with ⟨p,k⟩|⟨_,k⟩
  · exact fun g => (h.pin p).1 (g.trans k.symm)
  · exact k

omit [Field K] in
theorem fuel_shrink {t : State V K}
    (todo : t.todo ⊆ s.todo) (sleep : t.asleep ⊆ s.asleep)
    (groups : t.groups.card ≤ s.groups.card)
    (strict : t.todo ⊂ s.todo ∨ t.asleep ⊂ s.asleep ∨ t.groups.card < s.groups.card) :
    t.fuel < s.fuel := by
  have u := card_le_card todo
  have v := card_le_card sleep
  unfold fuel
  rcases strict with x|x|x
  · have := card_lt_card x; omega
  · have := card_lt_card x; omega
  · omega

end FastLDMI.Scan.State
