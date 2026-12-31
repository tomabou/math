import NR53.PinsJob

/-! Specialize the local traversal rule to internal and root jobs. Neither rule assumes any computed child values or repeated trials. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery.Pins
open Matrix Finset Skew Wedge Wedge.Recover Substitute.Pool
variable {F : Type} [Field F] {N : ℕ} {V : Type} [Fintype V] [DecidableEq V]
  {c : Channels F IDs V N} {a : V → Fin N} {A : Form F (Fin N → F)}
  {i j : V} {g : ℕ}
variable {x : Deck} {r : V → Fin N}
variable {D : Grid F} {d z : Fin N → F}
variable [DecidableEq F] {H : Type} {p : ℕ} {tag : V → H} {Q : H → Tagged F (Fin N) (Fin p)}
  {C : Labels.Return F → Prop}

variable {U : Type} [Fintype U] {Y : Family F (Fin N) U} {R : Hubs Y H}
    {G : R.Resolution} {k : H} {pin : Fin N} {b : Fin N → F}

theorem Two.job (h : Two x c r D Y.B (G.row k) z)
    (blank : ∀ i, c.member i noneChosen 0 0 1 1)
    (a₀ : Function.Injective tag) (w : ∀ i, G.together k (tag i)) (d₀ : z pin = 0)
    (m : ∀ i u, Q (tag i) (chosen p u) = c.member i u)
    (u : ∀ v : Labels.Return F, Shot (mount G k pin b A Q (chosen p v.2.2))
      pin z v.1 (atN N v.2.1) → C v) : Job x c r D p pin.val C := by
  refine ⟨h.toSites,fun g y => ?_⟩
  have t : Deck.Responds x (addr c r) c c.internal (callbacks x g) :=
    y.accept (fun _ => rfl) blank
  exact ⟨h.ready t,fun o s => u _ (h.result t s a₀ w d₀ m)⟩

variable {K : Matrix (Fin N) (Fin N) F} {L : Finset (Fin N)}
  {S : Set H} {π σ : Fin N → ℤ} {cost : Fin p → ℤ} {block : H → Set (Fin p)}

theorem FixedSet.job [Nonempty (Main L V)] (h : FixedSet x c r L D K)
    (n : ℕ) (blank : ∀ i, c.member i noneChosen 0 0 1 1)
    (a₀ : Function.Injective tag) (w : ∀ i, tag i ∈ S)
    (m : ∀ i u, Q (tag i) (chosen p u) = c.member i u)
    (pr : Channels.Priced (fun j => forget (Q j)) S π σ)
    (e : Compatible π σ A (matrixForm h.alt))
    (fees : ∀ j ∈ S, Recover.Priced (Q j) (block j) cost) (dis : S.PairwiseDisjoint block)
    (u : ∀ v : Labels.Return F, let U := chosen p v.2.2
      (∑ j ∈ U, cost j) = -(∑ j ∈ L, π j) ∧
      (∃ a y, Use Q S U (-(∑ j ∈ L, π j)) (-(∑ j ∈ L, σ j)) a y ∧
        vac (A.C (fixedAxes F L * a)) ≠ 0) → C v) :
    Job x c r D p n C := by
  refine ⟨h.toSites,fun g y => ?_⟩
  have t : Deck.Responds x (rootId c r L) c (c.fixedRoot L) (callbacks x g) :=
    y.accept (fun _ => rfl) blank
  exact ⟨h.ready t,fun o s => u _ (h.result t s a₀ w m pr e fees dis)⟩

end NR53.Recovery.Pins
