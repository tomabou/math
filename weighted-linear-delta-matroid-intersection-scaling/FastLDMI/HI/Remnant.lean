import FastLDMI.HI.Peel

/-!
# The invariant during removal of nonsplit auxiliary pairs

Cut membership stays on the original table until the final restriction.
Only pairs still pending deletion need the sparse-row certificate.
-/
namespace FastLDMI.HI
open LDMI Finset

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    {F : Frozen T I R K} {j i : R} {x y : V T I R} {w : Finset R}

def Frozen.keep (F : Frozen T I R K) : Finset R :=
  F.used.filter (fun j => F.cuts.any (fun e => tip j ∈ e.1 ∧ bud j ∉ e.1))

theorem Frozen.keep_iff :
    j ∈ F.keep ↔ j ∈ F.used ∧ ∃ e ∈ F.cuts, splits e.1 j := by
  simp [keep,splits]

omit [DecidableEq T] [DecidableEq I] in
theorem survives_mem {s : Finset T} {f : Finset I}
    (m : x ∈ slots s f w) (u : survives (bud j) (tip j) x) :
    x ∈ slots s f (w.erase j) := by
  rcases x with _|((_|_)|(_|_)) <;> simp [slots,survives,tip,bud] at * <;> grind

variable [Field K] [Fintype T] [Fintype I] [Fintype R] {M : Mat (Axes T I) K}
    {A : Mat (V T I R) K} {d : ℕ} {time : R → ℕ}

theorem Prepared.coincident (p : Prepared F M d time)
    (m : j ∈ F.used) (n : j ∉ F.keep) : Coincident F.cuts (bud j) (tip j) := by
  intro e h
  exact ⟨Frozen.Valid.bud_mem (p.dual.proper _ h),fun k =>
    by_contra fun no => n (Frozen.keep_iff.mpr ⟨m,e,h,k,no⟩)⟩

structure Remnant (F : Frozen T I R K) (M : Mat (Axes T I) K) (time : R → ℕ)
    (A : Mat (V T I R) K) (w : Finset R) : Prop where
  sub : w ⊆ F.used
  keep : F.keep ⊆ w
  same : Same M A w
  bank : Reserve A w time
  lower : FeasiblePrices A F.cuts F.p
  thin : ∀ j ∈ w, j ∉ F.keep → Thin A j
  support : ∀ x y, Edge A x y → x ∈ slots univ univ w
  sealed : ∀ e ∈ F.cuts, ∀ j ∈ w, tip j ∈ e.1 →
    ∀ y, Edge A (tip j) y → y ∈ e.1 ∨ y = bud j

theorem Prepared.remnant (p : Prepared F M d time) : Remnant F M time F.A F.used :=
  ⟨Subset.rfl,fun _ m => (Frozen.keep_iff.mp m).1,p.same,p.bank,p.dual.lower,
    fun _ m _ => p.thin _ m,p.support,p.sealed⟩

namespace Remnant
variable (h : Remnant F M time A w) (m : j ∈ w)
include h m

omit m in
theorem support_after (e : Edge (strip A (bud j) (tip j)) x y) :
    x ∈ slots univ univ (w.erase j) := by
  apply survives_mem _ (strip.first e).1
  rcases strip.path h.same.alt e with t|⟨t,_⟩|⟨t,_⟩ <;> exact h.support _ _ t

theorem still_sealed {s : Finset (V T I R) × ℕ} (hs : s ∈ F.cuts)
    (mi : i ∈ w.erase j) (t : tip i ∈ s.1)
    (e : Edge (strip A (bud j) (tip j)) (tip i) y)
    (eq : Coincident F.cuts (bud j) (tip j)) : y ∈ s.1 ∨ y = bud i := by
  obtain ⟨n,k⟩ := mem_erase.mp mi
  have inside := h.sealed _ hs _ k t
  rcases strip.path h.same.alt e with a|⟨a,b⟩|⟨a,b⟩
  · exact inside _ a
  · have there := (inside _ a).resolve_right (bud_ne_bud n.symm)
    have next := h.sealed _ hs _ m ((eq _ hs).mp there) _ b
    exact .inl (next.resolve_right (strip.first e).2.1)
  exact False.elim (a (h.bank.tips h.same.alt k m))

theorem peel (p : Prepared F M d time) (n : j ∉ F.keep)
    (order : ∀ i ∈ w.erase j, i ∉ F.keep → time i < time j) :
    Remnant F M time (strip A (bud j) (tip j)) (w.erase j) := by
  have eq := p.coincident (h.sub m) n
  refine ⟨(erase_subset _ _).trans h.sub,?_,h.same.strip m (h.bank.contact _ m),
    h.bank.peel h.same.alt m,
    eq.strip_contact h.same.alt h.lower (p.dual.auxiliary _ (h.sub m)),?_,
    fun _ _ e => h.support_after e,
    fun _ hs _ mi t _ e => h.still_sealed m hs mi t e eq⟩
  · intro i hi
    exact mem_erase.mpr ⟨ne_of_mem_of_not_mem hi n,h.keep hi⟩
  intro i hi ni
  have iw := mem_of_mem_erase hi
  obtain ⟨g,b,thin⟩ := h.thin _ iw ni
  refine ⟨g,b,fun y e => thin y ?_⟩
  rwa [Edge,h.bank.older h.same.alt m iw (order _ hi ni)] at e

end Remnant
end FastLDMI.HI
