import NR53.InitLabPeriodRestage
import NR53.PivotColor
import NR53.TraceForm
import NR53.WideLabUpperReversal
import NR53.OrioleScreenEntry

/-! Zero rows outside the selected axes remain zero in a regular principal pivot. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Skew Wedge Spin Spin.Deferred Front Phys Refill Restitch
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d h o k r : ℕ}
  {i j : Fin n} {x : Refill.File F} {a : Bool} {v : Fast.Ranges} {name tip : Mem ℕ}
  {π s p : Fin n → ℤ} {root ρ ν : Fin n → Fin n} {L : Set (Fin n)}
  {α : Spin.Structure (Fin n)} {X : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {C : Form F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ι : Type*} {T : ι → ℝ}
open Packing Ordinary Recovery.Extract Substitute.Pool
variable {S : Selection r} {τ : Reprice.Task (Ordinary.Name m S) n} {b : Addr}
open Phys.Reader Skew.Hubs
variable {β : Spin.Structure (Fin n)} {f : Fin n → Fin n}
    {J : Set (Fin n)} {G : Fin n → FamilyOut F (Fin n)}
    {E : Matrix (Fin n) (Fin n) F} {l : ℤ} {v₀ : Fin n → F}
open Wedge.Recover
variable {M : Mem ℕ} {c : Stock F} {mask : Mem Bool}
  {Y : Tagged F (Fin n) (Fin m)} {γ : Fin n → Bool} {W : Finset (Fin n)}
  {l₀ : IndexStack F} {α₀ : Fin n → Fin m → Prop}
variable {len : Mem ℕ} {D t H N : ℕ}
variable {K : Set (Fin n)} {δ : ℝ}
variable {real : Mem ℕ} {y y₀ : Cabinet F}
open Restart
variable {Ω : Form F (Fin n → F)} {i₂ : Fin n} {u₀ : Mem F} {i₀ : ↥S}
namespace Bound

theorem quiet_pivot {X₁ : List (Fin n)} {A N : Form F (Fin n → F)}
    (e : Principal X₁ (Spin.physical A) (Spin.physical N))
    (d : X₁.Nodup) (v : Regular (corner (Spin.physical A) X₁))
    (w : i ∉ X₁) (h : ∀ j, Spin.physical A i j = 0) :
    ∀ j, Spin.physical N i j = 0 := by
  intro j
  have r := e.equations (A.table_alt _) d v i j
  rw [sum_eq_single i] at r
  · rw [ite_eq_right w,show axis F i i = 1 by simp [axis],one_mul] at r
    rw [r,h]
    split
    next g => exact Pi.single_eq_of_ne (show j ≠ i from fun z => w (z ▸ g)) _
    rfl
  · intro k _ q
    rw [h,show axis F i k = 0 from Pi.single_eq_of_ne q _,ite_self,zero_mul]
  simp

theorem axis_zero {d : (Fin n → F) →ₗ[F] F}
    (e : ∀ i : Fin n, d (axis F i) = 0) : d = 0 := by
  apply (Pi.basisFun F (Fin n)).ext
  intro i
  rw [Pi.basisFun_apply]
  exact e i

/-! Horizontal basis changes are bijective. An outside coordinate is isolated exactly when it is isolated before applying all displayed charts. -/
theorem quiet_iff (u : Spin B) (v : Spin.Confined B L)
    (a : i ∉ L) (Ω : Form F (Fin n → F)) :
    (∀ j, Spin.physical (forestForm Ω B) i j = 0) ↔
    (∀ j, Spin.physical Ω i j = 0) := by
  have m (j : Fin n) :
      Spin.physical (forestForm Ω B) i j =
        Ω.val (axis F i) (Spin.mat B (axis F j)) := by
    rw [forest_step Ω u v.one]
    change Spin.physical (Spin.form B) i j +
      Ω.val (Spin.mat B (axis F i)) (Spin.mat B (axis F j)) = _
    rw [v.off a j,v.axis a,zero_add]
  constructor
  · intro t j
    have d : (Ω.val (axis F i)).comp (Spin.mat B) = 0 :=
      axis_zero fun k => (m k).symm.trans (t k)
    obtain ⟨x,h⟩ := (Spin.mat_bij u (by rw [v.one,map_one]; exact one_ne_zero)).2 (axis F j)
    change Ω.val (axis F i) (axis F j) = 0
    rw [← h]
    exact LinearMap.congr_fun d x
  intro t j
  have d : Ω.val (axis F i) = 0 := axis_zero t
  rw [m,d,LinearMap.zero_apply]

/-! The deferred correction has no outside rows, so the reversed root still separates every untouched gate. -/
theorem quiet_reversal {w₁ w₂ : ℤ} {t₁ : Ext F (Fin n → F)}
    {J₁ J₂ : List (Fin n)} {q : Fin n → ℤ} {P₁ : FamilyOut F (Fin n)}
    {B₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {A : Form F (Fin n → F)}
    (d : Upper.Build a X ρ π p s P B)
    (e : Upper.Reversal X ρ ν π p s B Ω w₁ w₂ t₁ J₁ J₂ q P₁ B₁ C A)
    (h : i ∉ X.zone) (m : i ∉ J₂) (r : ∀ j, Spin.physical Ω i j = 0) :
    ∀ j, Spin.physical C i j = 0 := by
  have f := e.display.clean.build
  apply (quiet_iff f.operator f.confined h C).mp
  have v : i ∉ J₁ ++ J₂ :=
    fun u => (List.mem_append.mp u).elim (fun a => h (e.subset i a)) m
  have a₀ := quiet_pivot e.pivoted e.nodup e.regular v
    ((quiet_iff d.operator d.confined h Ω).mpr r)
  intro j
  have t := a₀ j
  change A.val (axis F i) (axis F j) + Spin.physical (forestForm C B₁) i j = 0 at t
  rw [e.residue.off h,LinearMap.zero_apply,zero_add] at t
  exact t

/-! State only the observations on the original auxiliary axes needed by all later compact restrictions. -/
section
variable {a₁ : Ordinary.Answer} {opt : ℕ × ℕ × Bool}
   {τ₁ : Reprice.Task (Ordinary.Name m (chosen r a₁.2)) n}
variable {U V : Type} [Fintype U] {D₀ : Family F (Fin n) U} {R : Hubs D₀ V}
    {pieces : V → FamilyOut F (Fin n)}
    {g₀ : Fin n → Prop} {q₀ : Fin n → Fin n} {e₀ : ↥(chosen r a₁.2) → Fin n}
    {t₁ : Palette n m} {val₀ : Mem ℕ} {Y₁ : Tableau F}

structure GateFacts (τ : Reprice.Task (Ordinary.Name m S) n)
    (π p : Fin n → ℤ) (γ : Fin n → Bool) (A : Form F (Fin n → F)) : Prop where
  silent : IsolatedRows (Spin.physical A) (dummyRow τ)
  outer : ∀ i ∉ realm τ, p i = π i
  quiet : ∀ i, dummyRow τ i → p i = 0
  even : ∀ j, p (Units τ j) % 2 = 0
  light : ∀ j, γ (Units τ j) = true
  uniform : ∃ b, ∀ j, γ (gate τ j) = b

theorem entry_zero
    (v : EndGraph (startHubs R y.1.1) (litData y.1.1) g₀ q₀)
    (k : y.1.1.2.1 = 0) (h : g₀ i) :
    Stock.axisPrice n y i = 0 := by
  have e : eqRow D₀ y.1.1 i = 1 := v.gates.onGate i h
  rw [eqRow,k,zero_add] at e
  split at e
  · assumption
  exact (zero_ne_one e).elim

theorem entry_even
    (v : EndGraph (startHubs R y.1.1) (litData y.1.1) g₀ q₀)
    (w : OnRoot R y.1.1) (k : y.1.1.2.1 = 0) (h : g₀ i) :
    Stock.axisPrice n y (q₀ i) % 2 = 0 := by
  have a : R.ofAxis (q₀ i) = R.ofAxis i := (v.single i h).mate.1
  have b : R.hub (R.ofAxis i) = i := v.head i h
  have c : y.1.1.1.2 i.val = 0 := entry_zero v k h
  have r := congrArg Fin.val (w.same (q₀ i))
  rw [a,b,c] at r
  change (0 % 2 : ℤ).toNat = (Stock.axisPrice n y (q₀ i) % 2).toNat at r
  omega

/-! Outside the pair forest there are exactly the surviving unit and gate axes. Their columns have no stored length. -/
theorem entry_scope
    (v : Stock.Entrance (startHubs R y.1.1) y g₀ q₀ r a₁ e₀ b.2.2 opt)
    (a : ∀ i, g₀ i ↔ dummyRow τ₁ i) (m : ∀ j, e₀ j = Units τ₁ j) :
    Stock.scope R (others R g₀) = realm τ₁ := by
  ext i
  constructor
  · intro h
    by_contra e
    obtain ⟨j,rfl|rfl⟩ := external e
    · exact v.away j (by rw [m]; exact h)
    have w := (a _).mpr ⟨j,rfl⟩
    have t : R.hub (R.ofAxis (gate τ₁ j)) = gate τ₁ j := v.display.head _ w
    exact h (t.symm ▸ w)
  intro h g
  let j := R.hub (R.ofAxis i)
  have e : g₀ j := g
  rcases R.cover i with u|⟨t,u⟩
  · exact real_active τ₁ h (u.symm ▸ (a j).mp e)
  obtain ⟨l,w⟩ := (v.cover (q₀ j)).mpr ⟨j,e,rfl⟩
  have h₀ : R.tag t = R.ofAxis j := by
    rw [show R.ofAxis j = R.ofAxis i from R.own _,← u]
    rfl
  have d : R.tip t = q₀ j := (v.display.single _ e).only t h₀
  exact unit_out τ₁ l ((u.symm.trans (d.trans (w.symm.trans (m l)))) ▸ h)

theorem empty_price {L₀ : Set V} (v : Stock.Traceable R L₀ y c t₁ b val₀ root Y₁)
    (w : c.Present y R γ d m N) (h : i ∉ Stock.scope R L₀) :
    Stock.axisPrice n y i = leafPrice n (c.strip y) i := by
  have k := v.still i h
  have p₁ := (w.depth_valid i).head.mpr k
  rw [Stock.strip_leaf w.size (v.outside i h)]
  simp [leafPrice,startPrices,originalPrice,k,p₁,adjust,buried,Stock.axisPrice]

/-! Read the outside assumptions from an issued stage and the root source row. No conditions on gates are added to the reversal itself. -/
theorem observed_gates
    (v : Stock.Stage R y c t₁ b val₀ root Y₁ g₀ q₀ r a₁ e₀ opt H N d)
    (a : ∀ i, g₀ i ↔ dummyRow τ₁ i) (m : ∀ j, e₀ j = Units τ₁ j)
    (k : y.1.1.2.1 = 0) (g : AllGates D₀ g₀) :
    GateFacts τ₁ (leafPrice n (c.strip y)) (Stock.axisPrice n y)
      (Stock.columns n y) (matrixForm D₀.form) := by
  have r₀ := v.request
  have b₁ := r₀.display
  obtain ⟨_,w⟩ := v.image.branches
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i h j
    exact (matrix_at D₀.form i j).trans (g.silent i ((a _).mpr h) j)
  · rw [← entry_scope r₀ a m]
    intro i h
    exact empty_price v.image v.display h
  · intro i h
    exact entry_zero b₁ k ((a _).mpr h)
  · intro j
    obtain ⟨i,h,t⟩ := (r₀.cover _).mp (show ∃ u, e₀ u = Units τ₁ j from ⟨j,m j⟩)
    rw [← t]
    exact entry_even b₁ w.root k h
  · intro j
    rw [← m]
    simpa [Stock.columns,Hubs.side,small] using! r₀.sides j
  obtain ⟨w,h⟩ := b₁.view.mono
  refine ⟨w,fun j => h _ ?_⟩
  rw [b₁.gates.onGate _ ((a _).mpr ⟨j,rfl⟩)]
  exact one_ne_zero

end

end Bound

end NR53.Branched.Rescan.Period
