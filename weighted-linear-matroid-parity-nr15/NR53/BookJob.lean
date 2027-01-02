import NR53.BookZone

/-! The two gate addresses stay in the light prefixes for either incoming direction. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Finset Substitute Substitute.Pool NR53.Recovery.Labels
variable {F W : Type} [Field F] [DecidableEq F] {J K : Type*} {δ : ℝ}
open Force
namespace Book
variable {a : Argument F} {r : Panel.Reply} {P : Page F}
open Skew Skew.Hubs Wedge Wedge.Recover Groups Pins
variable {U H : Type} {D : Skew.Family F (Fin (size a)) U} {R : Hubs D H}
  {S : Set H} {π σ : Fin (size a) → ℤ}
  {b : Bool}
variable {d : Fan (Fin (size a)) (Fin (input a).count) (Fin (input a).h)}
  {f : Fin (input a).p × Bool → Fin (size a)}
  {ι : Fin (input a).p ⊕ Fin (input a).h → Fin (size a)}
variable {i j : Axis a}

section
open Heavy
open scoped Classical

section

omit [DecidableEq F] in
theorem gate_at (i : Bool) : within R S (.inl i) = .inl i :=
  ite_eq_left (by trivial : Sum.inl i ∈ zone R S)

namespace Parts
variable (l : Parts a R S d f ι)
include l

theorem lengths (i : Axis a) (t : i ∈ zone R S) :
    slot a i < if bit a i then (input a).c + (input a).a else (input a).d + (input a).b := by
  by_cases e : i = probe a
  · subst i
    have := l.r
    have := l.c
    rw [l.pin]; split <;> omega
  rw [bit,ite_eq_right e]
  split
  · exact (l.left i t e ‹_›).1
  · exact (l.right i t e (by simpa using ‹¬ direction a i = true›)).1

theorem gates (i : Bool) :
    (heavy a).base.gates (leg i) =
      (bit a (within R S (.inl i)),slot a (within R S (.inl i))) := by
  rw [gate_at]
  cases i
  · change store (input a).base.gates 1 (testRow a,0) 0 = _
    rw [store_other _ _ (by decide : (0:ℕ) ≠ 1),l.fixed]
    simp [bit,source,probe]
  · change store (input a).base.gates 1 (testRow a,0) 1 = (bit a (probe a),slot a (probe a))
    rw [store_same,l.pin,bit,ite_eq_left rfl]

theorem gate_low (i : Bool) :
    (heavy a).Low (bit a (within R S (.inl i))) (slot a (within R S (.inl i))) := by
  rw [gate_at]
  cases i
  · rw [bit,ite_eq_right (by simp [probe] : Sum.inl false ≠ probe a)]
    exact l.low
  · change (input a).Low _ (slot a (probe a))
    rw [l.pin,Low]
    split
    · exact l.r
    · exact l.c

end Parts

end

/-! Static page data and the original price of an incoming query suffice to meet the sparse heavy-child interface. -/
namespace Parts
variable (l : Parts a R S d f ι)
  {pin : Fin (size a)} {w g : ℤ}
  (t : Typed (sheet a) R S π σ)
  (q : Query π σ pin {j | R.ofAxis j ∈ S} w g (atN (size a) a.2))

section

include l t q

theorem fringe : Heavy.Fringe (heavy a) d f (bit a ∘ within R S)
    (slot a ∘ within R S) (lifted R S) := by
  refine ⟨⟨l.pure_inj,l.separatePos,?_,?_,?_,l.gates,?_,?_,?_,?_⟩,
      l.gate_low,?_,?_,?_,?_,l.ltag,l.rtag,l.empty_block⟩
  · intro j
    erw [Function.comp_apply,l.listed]
    simp only [bit,probe,reduceCtorEq,ite_false]
    exact l.side j
  · intro j
    erw [Function.comp_apply,l.listed]
    exact l.recs j
  · intro i b
    erw [Function.comp_apply,l.paired]
    simp only [bit,probe,reduceCtorEq,ite_false]
    erw [Function.comp_apply,l.paired]
    exact l.directSlot i b
  · intro i h
    have y := l.lengths _ (contained (R:=R) (S:=S) i)
    rw [Function.comp_apply] at h
    rw [ite_eq_left h] at y
    exact y
  · intro i h
    have y := l.lengths _ (contained (R:=R) (S:=S) i)
    rw [ite_eq_right (by rw [Function.comp_apply] at h; simp [h] : ¬ bit a (within R S i) = true)] at y
    exact y
  · intro i j
    exact l.toFields.vanish t q (contained i) (contained j)
  · intro i j
    exact l.toFields.cell (contained i) (contained j)
  · intro j;erw [Function.comp_apply,l.paired]; exact l.singles j
  · intro j h;erw [Function.comp_apply,l.listed];exact l.small j h
  · intro i;erw [Function.comp_apply,l.listed];exact l.rows i
  · intro i;erw [Function.comp_apply,l.listed];exact l.cols i

end

/-! The masks read from the two-terminal routine identify an actual successful set of local ports. -/
section

include l t q

theorem forced [Fintype U] (y : ∃ T, Wedge.confined R S T ∧
    R.success (atN (size a) a.2) T) :
    ∃ T, Wedge.confined R S T ∧ R.success (atN (size a) a.2) T ∧
      ∀ i, (slate a).used (idAt i) = true ↔ i ∈ actual (Set.range (R.port T)) := by
  obtain ⟨u,v⟩ := Heavy.Good.restricted (Heavy.good (heavy a)) (l.fringe t q)
    lift_alt agreement l.toScope
  obtain ⟨T,m,e,h⟩ := v (u.mpr y)
  refine ⟨T,m,e,?_⟩
  rw [h]
  exact l.toBits.slots l.toScope l.dim

end

end Parts

end

/-! A nonzero test at a full part determines a successful local substitution job from static data. The chosen support is proved to exist, not supplied as input. -/
section
variable [Fintype U] {G : R.Resolution} {k : H}
    {pin : Fin (size a)} {w g : ℤ}
    {A : Form F (Fin (size a) → F)} {v : Fin (size a) → F}
    {Q : H → Tagged F (Fin (size a)) (Fin (count a))}

theorem local_job
    (l : Parts a (R.inputRow (G.row k)) {j | G.together k j} d f ι)
    (t : Typed (sheet a) R {j | G.together k j} π σ)
    (e : G.full k) (m : G.row k pin ≠ 0)
    (q : Query π σ pin {j | G.together k (R.ofAxis j)} w g (atN (size a) a.2))
    (blank : ∀ j, G.together k j → Q j ∅ 0 0 1 1) :
    ∃ T, Wedge.confined R {j | G.together k j} T ∧ (R.inputRow (G.row k)).success (atN (size a) a.2) T ∧
      (∀ i, (slate a).used (idAt i) = true ↔ i ∈ actual (Set.range (R.port T))) ∧
      Pins.Job (slate a) (targets R T π σ Q) (tips R T) (heavy a).data (count a) pin.val
        (Groups.claim G k pin v A Q (atN (size a) a.2)) := by
  have t' : Typed (sheet a) (R.inputRow (G.row k)) {j | G.together k j} π σ :=
    ⟨t.size,t.gate,t.openAt,t.owns,t.price,t.bit,t.skip⟩
  obtain ⟨T,u,y,b⟩ := l.forced t' q (available e m q)
  have fit := l.toFields.fit (r:=(heavy a).run) t' q
  have ty : Typed (slate a) R {j | G.together k j} π σ := typed t
  have z : atN (size a) a.2 pin = 0 := by
    by_contra r;exact (q.supported _ r).2.1 rfl
  exact ⟨T,u,y,b,ty.job l.dim u y b ⟨fit.zero,fit.grid⟩ z blank⟩

end

end Book

end NR53.Recovery
