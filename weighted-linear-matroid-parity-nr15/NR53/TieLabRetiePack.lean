import NR53.TieLabExchange

/-! A clean postorder captures the unrestricted matrix on all exposed coordinates. Reading entries outside a top class therefore gives the entire boundary of any compatible chart. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Retie
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}
open Old
variable {B E A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {A H : Form F (Fin n → F)} {T₁ : FamilyOut F (Fin n)} {q : Fin n → ℤ}
  {Z : List (Fin n)} {ρ : Wedge.Spin.Session F (Fin n)}

theorem next_pull (v : x s = 0) :
    Pulls (changeAt s x)⁻¹ ((Matrix.toLin' (changeAt s x)ᵀ).comp M) M := by
  intro y
  rw [LinearMap.comp_apply,Matrix.toLin'_apply,Matrix.mulVec_mulVec,
    ← Matrix.transpose_mul,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (change_unit v)),Matrix.transpose_one,Matrix.one_mulVec]

theorem pulled (e : Taped (orderTag n κ).Known r o β π p σ T A₀) (A : Form F (Fin n → F)) :
    Uncut.change (physical ((orderTag n κ).motion A (o+β.nodes))) (basis n κ (o+β.nodes)) =
    Uncut.change (physical ((orderTag n κ).motion A o)) (basis n κ o) := by
  induction e with
  | void | pair => rfl
  | merge _ _ _ v w => rw [Spin.Structure.nodes,← Nat.add_assoc,w,v]
  | @raise o γ _ _ _ _ _ _ _ _ h _ _ _ _ _ _ _ _ _ _ z u =>
    rw [Spin.Structure.nodes,← Nat.add_assoc,((orderTag n κ).follows_motion A).move z h,
      table_step]
    change Uncut.change _ ((Old.advance n κ (o+γ.nodes)).comp (basis n κ (o+γ.nodes))) = _
    rw [Old.advance,Old.delta,known_pin z,z.row,(next_pull (column_off h)).change]
    exact u
  | adjust _ _ _ u => exact u

theorem chart_unique (w : Function.Injective M) (e : Uncut.change C M = Uncut.change K M) :
    C = K := by
  have a : Matrix.toLin' (dual M)ᵀ = M := LinearMap.ext (dual_apply M)
  have c : transport (dual M) C = transport (dual M) K := by
    rw [← transport_change,← transport_change,a]
    exact e
  have d := congrArg (transport (dual M)⁻¹) c
  rwa [transport_comp,transport_comp,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (dual_unit w)),
    transport_one,transport_one] at d

theorem read_back (e : Kept (orderTag n κ).Known r 0 β π p σ T A₀)
    (size : κ.1 = β.nodes) (blank : Blank β H)
    (w : physical (forestForm H A₀) = Uncut.change C (mat A₀)) :
    ∀ i j, ¬β.together i j → H.val (axis F i) (axis F j) = C i j := by
  let G := (orderTag n κ).motion (forestForm H A₀)
  have c := pulled e.taped (forestForm H A₀)
  rw [zero_add,← size,final_basis e.taped size] at c
  have u : physical (G κ.1) = C := by
    apply chart_unique (mat_bij e.taped.built.operator (vac_ne e.taped.built.confined.one)).1
    refine c.trans (Eq.trans ?_ w)
    change Uncut.change (physical (forestForm H A₀)) LinearMap.id = _
    ext i j
    simp [Uncut.change,axis]
  intro i j h
  have unseen : ¬ (orderTag n κ).Seen (orderTag n κ).count i j := by
    rintro ⟨m,a,b,v⟩
    exact h (e.taped.kins (Nat.zero_le _) (by rw [zero_add,← size];exact a) b v)
  have t := (e.routes size blank).2 i (Set.mem_univ _) j (Set.mem_univ _)
  rw [ite_eq_right unseen] at t
  exact t.symm.trans (congrFun (congrFun u i) j)

/-! Normalization of a single full chart by the empty exchange. It preserves the physical input, labels and lengths, while enforcing half-open records and witnessed priority. -/
theorem pack (z : Footprint r κ β root π p (Branched.signs color) J C M)
    (cost : ∀ i, π i = fees i.val)
    (sides : Twins root (Branched.signs color)) :
    ∃ D N, Between color p (price n κ fees) M N D ∧
      Footprint true (next n κ fees) β root π (price n κ fees) (Branched.signs color)
        J (transport D C) N ∧ Restitch.Played (orderTag n (next n κ fees)) β.zone π := by
  obtain ⟨T,A₀,A,h,u,l,b,_,w⟩ := z.saved
  have same := z.pairs.charge (s:=Branched.signs color) (fun i _ j _ => sides i j)
  obtain ⟨Q,B,H,D,v,k,m,g,t,c⟩ := replay h z.size cost z.full same l b
  rw [u] at v
  have x : physical (forestForm H B) = J := (congrArg physical t).trans w
  have a : J = Uncut.change (transport D C) (mat B) := z.chart.trans (v.pull.change C).symm
  exact ⟨_,_,v,⟨z.full,z.pairs,z.size,a,Q,B,H,k,rfl,m,g,read_back k z.size g (x.trans a),x⟩,c⟩

theorem len (n : ℕ) (κ : Replace.Packet F) (fees : Mem ℤ) (i : ℕ) :
    spanAt (next n κ fees) i = spanAt κ i := by
  let x := job n κ fees
  unfold spanAt partialSpan
  change (∑ o ∈ Finset.range x.count, if (x.newFlags o).2.2.2.2 i then
    (x.newFlags o).2.2.2.1.toNat else 0) = _
  apply sum_congr rfl
  intro k a
  have d := mem_range.mp a
  rw [Postorder.Job.newFlags,tab_in _ _ d]
  dsimp only
  rw [Postorder.Job.actions,tab_in _ _ d]
  rfl

theorem relax {check : Check F (Fin n)} (e : Kept check r o β π p σ T A₀) :
    Kept check false o β π p σ T A₀ := by
  induction e with
  | void => exact .void
  | pair a b c => exact .pair a b c
  | merge _ _ d a b => exact .merge a b d
  | raise _ a b c d e v f _ t j l =>
    exact .raise l a b c d e v f (by simp) t j
  | adjust _ t g y => exact .adjust y t g

theorem forget (e : Footprint r κ β root π p σ J C M) :
    Footprint false κ β root π p σ J C M := by
  obtain ⟨T,A,H,h,w⟩ := e.saved
  exact ⟨e.full,e.pairs,e.size,e.chart,T,A,H,relax h,w⟩

end NR53.Repair.Actual.Retie
