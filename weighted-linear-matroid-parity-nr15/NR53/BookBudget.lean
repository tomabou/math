import NR53.BookArrive
import NR53.BookEdges

/-! The unselected sheet bounds both candidate lists. The two gates are outside all flexible groups. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Finset Substitute Substitute.Pool NR53.Recovery.Labels
variable {F W : Type} [Field F] [DecidableEq F] {J K : Type*} {δ : ℝ}
open Force

namespace Book
variable {a : Argument F} {r : Panel.Reply} {P : Page F}

section
variable {z : Region} {y : ℕ} {b : Bool}

omit [Field F] [DecidableEq F]

def possible (a : Argument F) (i : ℕ) :=
  (sheet a).used i = true ∨ (selector a i).1 = 1 ∨ (selector a i).1 = 2

structure Quota (a : Argument F) (z : Region) (y : ℕ) : Prop where
  bound : size a ≤ z.N
  min : size a ≤ (sheet a).1
  max : (sheet a).1 ≤ size a+2
  openAt : ∀ i < (sheet a).1, (sheet a).flex i = true → i < size a
  all : ∀ b : Bool, ∃ X : Finset ℕ, X.card ≤ (if b then z.a+z.c else z.N) ∧
    ∀ i, (sheet a).flexibleAt b i → i ∈ X
  light : ∀ b : Bool, ∃ X : Finset ℕ, X.card ≤ (if b then z.c else z.d) ∧
    ∀ i, (sheet a).flexibleAt b i → (sheet a).owner i ≠ y → i ∈ X
  rows : ∃ X : Finset ℕ, X.card ≤ z.c+1 ∧
    ∀ i < size a, (sheet a).row i = true → possible a i →
      ((sheet a).flex i = true → (sheet a).owner i = y → False) → i ∈ X

theorem allowed {i} (t : i < (sheet a).1) (u : (refresh a r b).used i = true) :
    possible a i := by
  rw [used t,chosen] at u
  split at u
  · exact .inr (.inl ‹_›)
  split at u
  · exact .inr (.inr ‹_›)
  · exact .inl u

theorem Quota.flexible (q : Quota a z y) {j c}
    (v : (refresh a r b).flexibleAt c j) : (sheet a).flexibleAt c j := by
  obtain ⟨m,e,f⟩ := v
  rw [flex m] at f
  have w := q.openAt _ m f
  rw [row m,ite_eq_right (by omega : j ≠ size a+1)] at e
  exact ⟨m,e,f⟩

end

/-! Fees are attached to flexible tips only. If the links of distinct owners have disjoint subtrees, every run makes disjoint calls. -/
section
variable {b : Bool} {z : Region} {f : ℕ → Option z.H} {x : Deck}

structure Links (x : Deck) (z : Region) (f : ℕ → Option z.H) : Prop where
  live : ∀ i, (z.S i).Nonempty
  parent : ∀ i y, f i = some y → z.S y ⊂ z.S z.x
  variableAt : ∀ i < x.1, ∀ y, f i = some y → x.flex i = true
  separate : ∀ i < x.1, ∀ j < x.1, x.owner i ≠ x.owner j →
    ∀ y v, f i = some y → f j = some v → Disjoint (z.S y) (z.S v)

omit [Field F] [DecidableEq F] in
theorem Links.disjoint (h : Links (sheet a) z f) (d : (refresh a r b).Distinct) :
    Shares (refresh a r b) z f := by
  refine ⟨h.live,h.parent,?_⟩
  intro i u j v m p q y w e g
  apply h.separate i u j v _ y w e g
  intro t
  apply m
  apply d i u j v p q
  · rw [flex u]; exact h.variableAt i u y e
  · rw [flex v]; exact h.variableAt j v w g
  · rw [owner u,owner v,t]

end

/-! At most one selected variable has the heavy owner. The source and the probe add two more row addresses. -/
section
variable {z : Region} {y : ℕ} {b : Bool}

omit [Field F] [DecidableEq F]

theorem representative (x : Deck) (d : x.Distinct) (y : ℕ) :
    ∃ k : ℕ, ∀ i < x.1, x.used i = true → x.flex i = true → x.owner i = y → i = k := by
  by_cases t : ∃ i < x.1, x.used i = true ∧ x.flex i = true ∧ x.owner i = y
  · obtain ⟨j,m,u,f,e⟩ := t
    exact ⟨j,fun i l v g r => d i l j m v u g f (r.trans e.symm)⟩
  · exact ⟨0,fun i l u f e => (t ⟨i,l,u,f,e⟩).elim⟩

theorem Quota.geometry (q : Quota a z y) (d : (refresh a r b).Distinct) :
    Deck.Geometry (refresh a r b) z.a z.c z.d z.N y := by
  refine ⟨q.max.trans (Nat.add_le_add_right q.bound 2),?_,?_,?_⟩
  · obtain ⟨k,g⟩ := representative _ d y
    obtain ⟨X,m,j⟩ := q.rows
    refine ⟨Insert.insert k (Insert.insert (size a) (Insert.insert (size a+1) X)),?_,?_⟩
    · apply (card_insert_le _ _).trans
      have := card_insert_le (size a) (Insert.insert (size a+1) X)
      have := card_insert_le (size a+1) X
      omega
    · intro i t v
      simp only [Deck.take,Bool.and_eq_true,decide_eq_true_eq] at v
      simp only [mem_insert]
      by_cases h : i < size a
      · by_cases e : i = k
        · exact .inl e
        refine .inr (.inr (.inr (j i h ?_ (allowed t v.1) ?_)))
        · have w := v.2
          rw [row t,ite_eq_right (by omega : i ≠ size a+1)] at w
          exact w
        · intro f m; exact e (g i t v.1 ((flex t).trans f) ((owner t).trans m))
      · have u := lt_of_lt_of_le t q.max
        exact .inr (by omega)
  · intro c
    obtain ⟨X,m,u⟩ := q.all c
    exact ⟨X,m,fun i h => u i (q.flexible h)⟩
  · intro c
    obtain ⟨X,m,u⟩ := q.light c
    refine ⟨X,m,fun i h e => u i (q.flexible h) ?_⟩
    rw [owner h.1] at e
    exact e

end

end Book

/-! A child pointer is needed only if its direction participates in a successful test. The selection itself remains the output of the actual two-gate program. -/
section

namespace Book
variable {a : Argument F} {r : Panel.Reply} {P : Page F}
open Skew Skew.Hubs Wedge Wedge.Recover Groups Pins
variable {U H : Type} {D : Skew.Family F (Fin (size a)) U} {R : Hubs D H}
  {S : Set H} {π σ : Fin (size a) → ℤ}
  {i : Fin (size a)} {b : Bool}
variable {Q : H → Tagged F (Fin (size a)) (Fin (count a))}
  {u : U} {T : Finset U} {w : Directory F J} {z : Region} {ref : ℕ → Option z.H}

def Handles (w : Directory F J) (a : Argument F) (z : Region) (ref : ℕ → Option z.H)
    {D : Skew.Family F (Fin (size a)) U} (R : Hubs D H)
    (π σ : Fin (size a) → ℤ) (Q : H → Tagged F (Fin (size a)) (Fin (count a))) (u : U) :=
  match ref (R.tip u).val with
  | none => Leaf a R π σ Q u
  | some v => Descent w a R π σ Q u (z.atNode v)

structure Selected (w : Directory F J) (a : Argument F) (z : Region) (ref : ℕ → Option z.H)
    {D : Skew.Family F (Fin (size a)) U} (R : Hubs D H) (S : Set H)
    (π σ : Fin (size a) → ℤ) (Q : H → Tagged F (Fin (size a)) (Fin (count a)))
    (f : Fin (size a) → F) : Prop where
  odd : ∀ i, σ i % 2 = 1
  nodes : ∀ T, Wedge.confined R S T →
    (R.inputRow f).success (atN (size a) a.2) T →
    ∀ u ∈ T, Handles w a z ref R π σ Q u

variable {f : Fin (size a) → F}

end Book
namespace Book
variable {a : Argument F} {w : Directory F J} {n : J}
open Skew Skew.Hubs Wedge Wedge.Recover Groups Pins
variable {U H : Type} {D : Skew.Family F (Fin (size (w.arg n))) U} {R : Hubs D H}
    {S : Set H} {π σ : Fin (size (w.arg n)) → ℤ} {T : Finset U}
    {Q : H → Tagged F (Fin (size (w.arg n))) (Fin (count (w.arg n)))}

variable {f : Fin (size (w.arg n)) → F}

theorem Selected.connected
    (h : Selected w (w.arg n) (w.zone n) (w.ref n) R S π σ Q f)
    (t : Wedge.confined R S T) (m : (R.inputRow f).success (atN (size (w.arg n)) (w.arg n).2) T) :
    Connected w n (targets R T π σ Q) (tips R T) := by
  intro k v q
  have e := h.nodes T t m k.val k.property
  unfold Handles at e
  dsimp only [tips,targets] at *
  generalize w.ref n (R.tip k.val).val = l at e ⊢
  cases l
  · exact at_leaf e h.odd k.property v q
  obtain ⟨j,g,p,l⟩ := e.2 v q
  exact ⟨j,g,p,fun y b => Pins.from_shot q (l y b) e.1 (fun _ => rfl)⟩
end Book

end

/-! Form a physical internal node directly from the static directory, the pivot and the incoming nonzero test. -/
namespace Book
variable {a : Argument F} {r : Panel.Reply} {P : Page F}

section
open Skew Skew.Hubs Wedge Wedge.Recover Groups Pins
variable {w : Directory F J} {n : J}
    {U H : Type} {D : Skew.Family F (Fin (size (w.arg n))) U} {R : Hubs D H}
    {S : Set H} {π σ : Fin (size (w.arg n)) → ℤ} {T : Finset U}
    {Q : H → Tagged F (Fin (size (w.arg n))) (Fin (count (w.arg n)))}
variable [Fintype U] {G : R.Resolution} {k : H}
  {pin : Fin (size (w.arg n))} {c g : ℤ}
  {A : Form F (Fin (size (w.arg n)) → F)} {v : Fin (size (w.arg n)) → F}
  {d : Fan (Fin (size (w.arg n))) (Fin (input (w.arg n)).count) (Fin (input (w.arg n)).h)}
  {f : Fin (input (w.arg n)).p × Bool → Fin (size (w.arg n))}
  {ι : Fin (input (w.arg n)).p ⊕ Fin (input (w.arg n)).h → Fin (size (w.arg n))}

theorem internal
    (l : Parts (w.arg n) (R.inputRow (G.row k)) {j | G.together k j} d f ι)
    (t : Typed (sheet (w.arg n)) R {j | G.together k j} π σ)
    (e : G.full k) (m : G.row k pin ≠ 0)
    (q : Query π σ pin {j | G.together k (R.ofAxis j)} c g (atN (size (w.arg n)) (w.arg n).2))
    (blank : ∀ j, G.together k j → Q j ∅ 0 0 1 1)
    (links : Selected w (w.arg n) (w.zone n) (w.ref n) R {j | G.together k j} π σ Q (G.row k))
    (p : pivot (w.arg n) = pin.val)
    (r : w.claim n = Groups.claim G k pin v A Q (atN (size (w.arg n)) (w.arg n).2)) :
    Nonempty (Node w n) := by
  classical
  obtain ⟨T,s,m₀,_,h⟩ := local_job (A:=A) (v:=v) l t e m q blank
  refine ⟨⟨↥T,targets R T π σ Q,tips R T,?_,links.connected s m₀⟩⟩
  rw [p,r]
  exact h

end

/-! Local job correctness implies all output-dependent size bounds. The remaining conditions only inspect the original page and its tree. -/
structure Budgeted (a : Argument F) (z : Region) (f : ℕ → Option z.H) : Prop where
  works : Heavy.Size (input a)
  panel : Prefix z.a z.c z.d z.N (input a)
  quota : ∃ y, Quota a z y
  links : Links (sheet a) z f
  mass : initial a = z.m
  labels : count a ≤ z.N
  active : branch a = true

theorem Directory.legal_of (w : Directory F J)
    (h : ∀ i, Budgeted (w.arg i) (w.zone i) (w.ref i))
    (v : ∀ i, Nonempty (Node w i)) : w.Legal := by
  have d (i : J) : (slate (w.arg i)).Distinct := (v i).some.job.toSites.distinct
  refine ⟨fun i => ?_,fun i => ?_,fun i => (h i).quota.choose_spec.bound,?_,?_,
    fun i => (h i).mass,fun i => (h i).labels,fun i => (h i).active⟩
  · have r := (h i).works
    exact ⟨r.pos,r.width,r.groups,r.purePairs,r.shared,r.firstRows⟩
  · have r := (h i).panel
    exact ⟨r.heavy,r.tail,r.rows,r.cols⟩
  · intro i
    obtain ⟨y,t⟩ := (h i).quota
    exact ⟨y,t.geometry (r:=(heavy (w.arg i)).run) (b:=testRow (w.arg i)) (d i)⟩
  · intro i
    exact (h i).links.disjoint (r:=(heavy (w.arg i)).run) (b:=testRow (w.arg i)) (d i)

end Book

end NR53.Recovery
