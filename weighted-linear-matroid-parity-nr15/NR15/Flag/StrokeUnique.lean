import NR15.Flag.GlassMount

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Stroke
open NR53 Finset Matrix Skew Skew.Hubs Wedge Phys Front
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open scoped Classical
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U]
    {n j k : ℕ} {D : Family F (Fin n) U} {R : Hubs D H}
    {P : H → FamilyOut F (Fin n)} {i o : Fin n}
    {A B C K J : Matrix (Fin n) (Fin n) F}
    {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
    {x y : Cabinet F} {v W : Grid F}
    {f a : Fin n → Fin n} {L : Set (Fin n)}
    {p p' : Fin n → Pile F} {u u' : Fin n → Fin n → F}
    {d e : Plate F n}

/-- The current piles determine the linear coordinates of every original
axis. This holds for every witness of the physical view. -/
theorem coordinate (t : Phys.Tree A f p i L u) (h : Phys.Tree A f p i L u') :
    ∀ j ∈ L, u j = u' j := by
  induction t generalizing u' with
  | @leaf h₀ i L u a _ b _ e =>
    cases h with
    | leaf _ _ _ _ w => exact fun j m => (e _ m).trans (w _ m).symm
    | node _ _ _ w _ _ _ => exact ((w.exists_at i a).ne' (b i a)).elim
  | @node h₀ i L u z d a g m s old _ e ih =>
    cases h with
    | leaf _ _ b _ _ => exact ((s.exists_at i a).ne' (b i a)).elim
    | @node _ _ _ _ z' d' _ g' m' s' old' _ e' =>
      have pin (j) (v : j ∈ L) : d.pin j = d'.pin j :=
        Fin.ext ((s.head _ v).symm.trans (s'.head _ v))
      have scalar (j) (v : j ∈ L) : d.scalar j = d'.scalar j :=
        (s.coeff _ v).symm.trans (s'.coeff _ v)
      intro j b
      have y := g j b
      have y' := g' j b
      rw [← pin _ b] at y'
      have cell : d'.cell (d.pin j) = d.cell (d.pin j) := by
        ext k
        constructor
        · intro v
          exact (pin _ (m' _ y' v)).trans v
        intro v
        exact (pin _ (m _ y v)).symm.trans v
      have r := old' _ y'
      rw [cell] at r
      have w (k) (l : k ∈ d.cell (d.pin j)) : Pile.Same (d'.old k) (d.old k) := by
        have d₀ := s.from_old _ (m _ y l)
        have d₁ := s'.from_old _ (m _ y l)
        exact d₁.trans ⟨d₀.len.symm,d₀.height.symm,
          fun t q => (d₀.cells t (d₀.height.symm ▸ q)).symm⟩
      have b₀ := ih _ y (r.change (fun k l => .inr (w k l)) (fun _ _ => rfl)) j rfl
      rw [e j b,e' j b,← b₀]
      have z₀ : Within L (z j) := ((old _ y).local_row j rfl).widen (m _ y)
      exact z₀.same (fun k l => by rw [Plate.axis_at,Plate.axis_at,scalar k l])

theorem table (v : Uncut A f p a B K M) (w : Uncut A f p a C J N) : K = J := by
  have e : M = N := by
    apply (Pi.basisFun F (Fin n)).ext
    intro i
    rw [Pi.basisFun_apply]
    exact coordinate (v.chart.trees _ (v.chart.fixed i)) (w.chart.trees _ (v.chart.fixed i)) i rfl
  subst N
  ext i j
  obtain ⟨x,h,r⟩ := v.preimage i
  obtain ⟨y,g,t⟩ := v.preimage j
  have b := h.pairing g (M:=M) (A:=A) (B:=K) (fun l _ m _ => v.all l m)
  have c := h.pairing g (M:=M) (A:=A) (B:=J) (fun l _ m _ => w.all l m)
  rw [r,t,axis_dot] at b c
  exact (dot_axis _ _).symm.trans ((b.symm.trans c).trans (dot_axis _ _))

theorem unique (v : Uncut A f p a B K M) (w : Uncut A f p a C J N) : K = J ∧ M = N := by
  refine ⟨table v w,?_⟩
  apply (Pi.basisFun F (Fin n)).ext
  intro i
  rw [Pi.basisFun_apply]
  exact coordinate (v.chart.trees _ (v.chart.fixed i)) (w.chart.trees _ (v.chart.fixed i)) i rfl

end NR15.Flag.Stroke
