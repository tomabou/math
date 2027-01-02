import NR15.Tier.IeSupport
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Book.Double.Roof
open Finset Matrix Skew Skew.Hubs Wedge Wedge.Recover Substitute.Pool
variable {F U H : Type} [Field F] {N p : ℕ}
  {D : Skew.Family F (Fin N) U} {R : Hubs D H} {S : Set H} {T : Finset U}
  {π σ : Fin N → ℤ} {Q : H → Tagged F (Fin N) (Fin p)}
  {B : H → Set (Fin p)} {cost : Fin p → ℤ} {J : Finset (Fin p)}
  {A : Form F (Fin N → F)} {Z : Finset (Fin N)}

open _root_.NR53.Recovery.Labels
variable [DecidableEq F] {a : Argument F} {z : Region} {f : ℕ → Option z.H}
  {δ : ℝ} {c : ℕ} {solve : Solver F}


structure Dock (a : Argument F) (z : Region) (f : ℕ → Option z.H)
    {D : Skew.Family F (Fin N) U} (R : Hubs D H) (S : Set H) (π σ : Fin N → ℤ)
    (Q : H → Tagged F (Fin N) (Fin p)) : Prop where
  axis : size a = N
  labels : count a = p
  mass : initial a = z.m
  low : count a ≤ z.N
  span : size a ≤ z.N
  branch : Labels.branch a = true
  top : root a = true
  zero : ∀ i < size a, (selector a i).1 = 0
  full : ∃ g, input a = Packing.blankHead g
  rows : ∃ L : Finset (Fin N), L.card ≤ z.m ∧
    ∀ i : Fin N, (sheet a).row i.val = true → i ∈ L
  refs : Links (sheet a) z f
  child : ∀ u, R.tag u ∈ S →
    Supplies (Q (R.tag u)) (R.hub (R.tag u)) {i | R.ofAxis i = R.tag u} π σ
      (link a (R.hub (R.tag u)).val) ((f (R.tip u).val).map z.atNode) (initial a) a.1.2.2

theorem Dock.run [Fintype U] (d : Dock a z f R S π σ Q)
    (h : Groups.RootFit (sheet a) R S Z T (input a).data)
    (t : Groups.Typed (sheet a) R S π σ)
    (r : Groups.Prices R S π σ A Q cost B)
    (w : ∀ i ∈ S, UnitAtEmpty (Q i))
    (e : ∀ i ∈ S, Realizes π σ (forget (Q i)) (virtuals R i))
    (two : Z.card = 2)
    (cap : ∀ P, Wedge.confined R S P → invertible R Z P → T.card ≤ 2*P.card)
    (p₀ : Solves δ solve c) :
    let y := (solve.run a).1
    Groups.Result Q S Z π σ A cost y ∧
    ((solve.run a).2:ℝ) ≤ c * bill (9/4+δ) z a y ∧
    (shortPage a).n true ≤ 1 + 2*(Substitute.Pool.chosen p y.2.2).card := by
  classical
  have l := d.axis
  have k := d.labels
  subst N p
  obtain ⟨i,b⟩ := card_pos.mp (by omega : 0 < Z.card)
  let : Nonempty (Recover.Main Z ↥T) := ⟨.inl ⟨i,b⟩⟩
  have v : Crown a R S π σ Z T A Q cost B := ⟨h,t,d.top,d.zero,r⟩
  have m : Capacity a R T z.m z.N 0 (fun _ => 0) :=
    ⟨z.shape.one,z.shape.le,d.low,d.span,z.shape.one.trans_le d.mass.ge,
      by simp,d.mass.ge,d.rows,d.full,d.branch⟩
  have q : Double.Children a R S π σ Q z f := by
    intro j t
    have g := e _ t
    rw [leaves_set] at g
    exact ⟨g,d.child _ t⟩
  obtain ⟨b₀,b₁⟩ := p₀ a z f _ d.top (cabin v m d.mass d.refs q)
  refine ⟨b₀,b₁,?_⟩
  obtain ⟨P,u,o,x⟩ := justification b₀ r w e
  rw [root_page h.dim d.zero]
  have y := v.sizes.1
  have := cap _ u o
  omega

end NR53.Recovery.Book.Double.Roof
