import NR53.GroupTwo

/-! Pass the root support unchanged, reordering the two variable ports without touching any prescribed singleton. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Matrix Finset Skew Skew.Hubs Wedge Wedge.Recover Substitute.Pool
namespace Groups
variable {F H U : Type} [Field F] {N p : ℕ} {x : Deck}
  {D : Family F (Fin N) U} {R : Hubs D H} {S : Set H} {T : Finset U}
  {P s : Fin N → ℤ} {Q : H → Tagged F (Fin N) (Fin p)}
open Pins
variable {Z : Finset (Fin N)} {m : Grid F}

def reflect (Z : Finset (Fin N)) (T : Finset U) : Main Z ↥T → Main Z ↥T
  | .inl i => .inl i
  | .inr (i,b) => .inr (i,!b)

theorem twice : Function.Involutive (reflect Z T) := by
  rintro (i|⟨i,(_|_)⟩) <;> rfl

theorem rootEq : rootAt (targets R T P s Q) (tips R T) Z =
    injectPorts R Z T ∘ reflect Z T := by
  funext i
  rcases i with i|⟨i,(_|_)⟩ <;> rfl

theorem rootRange : Set.range (rootAt (targets R T P s Q) (tips R T) Z) =
    Set.range (injectPorts R Z T) := by
  rw [rootEq,Set.range_comp,twice.surjective.range_eq,Set.image_univ]

theorem regular (h : invertible R Z T) :
    Regular (D.B.submatrix (rootAt (targets R T P s Q) (tips R T) Z)
      (rootAt (targets R T P s Q) (tips R T) Z)) := by
  classical
  rw [range_regular,rootRange,rootEq]
  exact ⟨h.1.comp twice.injective,h.2⟩

theorem port_inj (h : invertible R Z T) : Function.Injective (R.port T) :=
  fun _ _ e => Sum.inr.inj (h.1 (a₁:=.inr _) (a₂:=.inr _) e)

theorem apart (h : invertible R Z T) (i : ↥T) : R.hub (R.tag i) ∉ Z := by
  intro e
  have k := h.1 (a₁:=.inr (i,true)) (a₂:=.inl ⟨_,e⟩) rfl
  contradiction

/-! The actual root matrix and its selected virtual support imply the fixed-set substitution invariant. -/
structure RootFit (x : Deck) (R : Hubs D H) (S : Set H) (Z : Finset (Fin N))
    (T : Finset U) (m : Grid F) : Prop where
  dim : x.1 = N
  reserved : ∀ i ∈ Z, R.ofAxis i ∉ S
  used : ∀ i : Fin N, x.used i.val = true ↔ i ∈ Set.range (injectPorts R Z T)
  valid : invertible R Z T
  inside : Wedge.confined R S T
  zero : ∀ i j : Fin N, x.present i.val → x.present j.val →
    x.row i.val = x.row j.val → D.B i j = 0
  grid : ∀ i j : Fin N, x.present i.val → x.present j.val →
    x.row i.val = true → x.row j.val = false → m (x.num i.val) (x.num j.val) = D.B i j

theorem RootFit.fixed (h : RootFit x R S Z T m) (d : Typed x R S P s) :
    FixedSet x (targets R T P s Q) (tips R T) Z m D.B := by
  have f (i : ↥Z) : x.flex i.val.val = false := by
    rw [← Bool.not_eq_true,d.openAt]
    exact fun y => h.reserved _ i.property y.1
  have g : ∀ i : Fin N, x.used i.val = true → x.flex i.val = true →
      i ∈ Set.range (R.port T) := by
    intro i u b
    obtain ⟨j|j,rfl⟩ := (h.used i).mp u
    · change x.flex j.val.val = true at b
      rw [f] at b; contradiction
    · exact ⟨j,rfl⟩
  refine ⟨d.sites h.inside (port_inj h.valid) g,h.dim,f,apart h.valid,?_,
    regular h.valid,D.form,h.zero,h.grid⟩
  rw [rootRange];exact h.used

/-! The named support accounts for the exact sum of the original charges. Its exterior certificate uses the same singleton axes. -/
section
variable {cost : Fin p → ℤ} {B : H → Set (Fin p)} {A : Form F (Fin N → F)}

def Result (Q : H → Tagged F (Fin N) (Fin p)) (S : Set H) (Z : Finset (Fin N))
    (P s : Fin N → ℤ) (A : Form F (Fin N → F)) (cost : Fin p → ℤ) (v : Labels.Return F) :=
  let W := chosen p v.2.2
  (∑ j ∈ W, cost j) = -(∑ j ∈ Z, P j) ∧
    ∃ a y, Use Q S W (-(∑ j ∈ Z, P j)) (-(∑ j ∈ Z, s j)) a y ∧
      vac (A.C (fixedAxes F Z * a)) ≠ 0

structure Prices (R : Hubs D H) (S : Set H) (P s : Fin N → ℤ)
    (A : Form F (Fin N → F)) (Q : H → Tagged F (Fin N) (Fin p))
    (cost : Fin p → ℤ) (B : H → Set (Fin p)) : Prop where
  blank : ∀ j ∈ S, Q j ∅ 0 0 1 1
  pr : Channels.Priced (fun j => forget (Q j)) S P s
  eq : Compatible P s A (matrixForm D.form)
  fees : ∀ j ∈ S, Recover.Priced (Q j) (B j) cost
  dis : S.PairwiseDisjoint B

theorem RootFit.job [DecidableEq F] [Nonempty (Main Z ↥T)] (h : RootFit x R S Z T m)
    (d : Typed x R S P s) (r : Prices R S P s A Q cost B) (n : ℕ) :
    Pins.Job x (targets R T P s Q) (tips R T) m p n (Result Q S Z P s A cost) := by
  classical
  have y := h.fixed (Q:=Q) d
  refine y.job (tag:=fun i : ↥T => R.tag i) (Q:=Q) n ?_
    (distinct_tag (port_inj h.valid)) (fun i => h.inside _ i.property)
    (fun _ _ => rfl) r.pr r.eq r.fees r.dis (fun _ => id)
  intro i
  have e : chosen p Substitute.Pool.noneChosen = ∅ := by ext; simp [Substitute.Pool.noneChosen]
  change Q _ (chosen p Substitute.Pool.noneChosen) 0 0 1 1
  rw [e]
  exact r.blank _ (h.inside _ i.property)

end

end Groups

end NR53.Recovery
