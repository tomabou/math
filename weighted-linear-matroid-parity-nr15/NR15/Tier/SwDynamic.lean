import NR15.Tier.SwMetric
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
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

variable {α γ : Spin.Structure (Fin n)} {T' : FamilyOut F (Fin n)}
  {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' p' σ' : Fin n → ℤ} {chk : Check F (Fin n)} {Y₀ : Set (Fin n)}
  {F₀ : Form F (Fin n → F)} {G : Matrix (Fin n) (Fin n) F}

variable {init : Fin n → ℤ} {cuts : Postorder.Split.Table}
local notation "r₀" => Old.replay τ y H₀
local notation "u₀" => Route.columns r₀ o b
local notation "k₀" => onChildren (Route.owner r₀ (o+b)) (Route.contact r₀ o)

local notation "d₀" => Route.delay r₀ o b
local notation "J₀" => Uncut.change (adjusted s d₀ k₀ u₀) (Route.basis r₀ o)
open Skew.Hubs Phys.Reader.Collect Roll
variable {U H : Type} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {P₀ : H → FamilyOut F (Fin n)}

set_option maxHeartbeats 1000000 in
theorem verify (a : Stacked A z P₀) (b : Binary root)
    (m : Uncut J root (piles n z) (Wedge.home A) B.B C M)
    (t : ∀ i, TrueDepth (piles n z i)) :
    ∃ β, Footprint false (Collect.extract (Roll.layer z)) β root (leafPrice n z)
      (evalAt n z.1.1.1.2) (Front.paint n z.1.1) J C M ∧
    (∀ i j, β.together i j ↔ A.ofAxis i = A.ofAxis j) := by
  let p := evalAt n z.1.1.1.2
  let s := Front.paint n z.1.1
  let h := piles n z
  let f := Wedge.home A
  let Y := centers f Set.univ
  let T := fun k => P₀ (A.ofAxis k)
  have g : currentPin n z = f := (Phys.printed a.root.data).1
  have atHome (i) : f i ∈ Y := ⟨trivial,m.chart.fixed i⟩
  have q : Covers (Roll.layer z) f p h Y := by
    refine ⟨a.root.data.length,fun i _ => a.root.data.hub i,
      fun _ _ => rfl,fun _ _ => Pile.Same.refl _,fun i e => (e (atHome i)).elim⟩
  have shelves (k) (u : k ∈ Y) : Shelf s p h k (part f k) (T k) := by
    rw [segment _ u.2]
    have r := a.saved (A.ofAxis k)
    rw [show A.hub (A.ofAxis k) = k from u.2] at r
    exact r
  have past (k) (_ : k ∈ Y) : Past h (leafPrice n z) p k (part f k) := by
    intro i hi
    rw [leafPrice,g,startPrices,show f i = k from hi]
    exact ⟨t _,rfl⟩
  obtain ⟨j,_⟩ := ByOwner.records (b₀:=Collect.start (Roll.layer z)) b (s:=s) paint_odd q shelves
    (fun k u => m.chart.trees k u.2) past (Nat.lt_succ_self _)
  have y : f ⁻¹' Y = Set.univ := Set.ext fun i => iff_true_intro (atHome i)
  rw [y] at j
  obtain ⟨_,β,P,A₀,len,zone,d,e,l,keep₀,_,g₀⟩ := j
  have k := keep₀ _ (.refl _)
  have h₀ := k.taped.built
  have v : (Collect.extract (Roll.layer z)).1 = β.nodes := by
    change 0 + β.nodes = (Collect.extract (Roll.layer z)).1 at len
    rwa [zero_add,eq_comm] at len
  have mat_eq : mat A₀ = M := by
    apply (Pi.basisFun F (Fin n)).ext
    intro i
    rw [Pi.basisFun_apply]
    change mat A₀ (axis F i) = M (axis F i)
    have g₁ := g₀.axis_at i (Set.mem_univ i)
    rw [basisElt,h₀.axis] at g₁
    simpa only [first_atom] using congrArg firstVec g₁
  have clean : ∀ i j, f i = f j → B.B i j = 0 :=
    fun i j v => a.clean i j ((home_iff _ _ _).mp v)
  have view₀ := whole m.chart (L:=Set.univ) (fun _ => iff_of_true trivial trivial)
    (fun i h => (h trivial).elim) (zone ▸ h₀.confined) g₀
  refine ⟨β,⟨zone,d,v,?_,P,A₀,matrixForm B.form,k,mat_eq,?_,?_,?_,?_⟩,
    fun i j => Iff.trans ⟨e i j,l i trivial j trivial⟩ (home_iff _ _ _)⟩
  · ext i j; exact m.all i j
  · intro i j;exact (a.root.priced i).lower j
  · intro i j v;rw [matrix_at,clean _ _ (e i j v)]
  · intro i j v;rw [matrix_at,m.exterior (mt (l i trivial j trivial) v)]
  ext i j
  exact (view₀.project h₀.confined.one _ (Set.mem_univ i) (Set.mem_univ j)).trans
    (restore_entry m.chart clean B.form _ _)

theorem meet_stack (a : Old.Source τ y r α π p init J C W)
    (c : Old.Scene τ y r α p init J C W cuts H₀)
    (g : Segment r₀ (rowBits n y.rows) o b s) (m : o+b ≤ y.count)
    (w : Stacked A z P₀)
    (h : Uncut J₀ (Recording.label τ) (piles n z) (Wedge.home A) B.B D M)
    (t : ∀ i, TrueDepth (piles n z i))
    (k : Pulls G M ((r₀).basis o))
    (u : Window ((r₀).price (o+b)) (evalAt n z.1.1.1.2) (exiting G s u₀) l)
    (l₁ : 0 ≤ l) (e : l < (r₀).now o b)
    (x : i ∈ (r₀).zone o) (v : j ∈ (r₀).zone o) : A.ofAxis i = A.ofAxis j := by
  obtain ⟨_,f,q⟩ := verify w (Phys.Reader.binary τ) h t
  exact meet a c g m f A.ofAxis (fun i j => (q i j).mp) k u l₁ e x v

end NR15.Radius
