import NR15.Flag.StrokeSurvey

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Stroke
open NR53 NR53.Branched NR53.Branched.Events NR53.Forest
open Phase Locations Graph
open Finset Matrix Skew Skew.Hubs Wedge Front Phys Phys.Uncut
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {r p n : ℕ} {A : Mat F r p}
  {t : TreeData} {G : Locations r t.1 (count t+1)}
  {S S₀ : Selection r} {J : Selection p} {w : Mem Bool} {a : Mem ℤ}
  {M L N : ℕ} {f : Fin (count t+1) → ℕ} {key : Depot F}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {e : Reprice.Task (Ordinary.Name p S₀) n}
  {s : S ⊆ S₀} {K : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {B : RankedGrid F}

theorem Armed.cued (u : Armed n K root key B) (v : Mounted e s key R P)
    (active : sign S w) (pos : 0 < N) :
    Window.Cued (((Forest.request r p a t w),key) : Branched.Job F) B (Window.height (((Forest.request r p a t w),key) : Branched.Job F) N) (Window.columns (((Forest.request r p a t w),key) : Branched.Job F) N) N := by
  have sub : Window.rows key ≤ Window.axes key := by
    rw [Window.axes,v.length]
    exact v.stack.root.data.bound
  refine ⟨?_,⟨sub,?_,?_,?_,pos,?_⟩,?_⟩ <;>
    try simp only [Window.height,Window.columns]; omega
  intro m
  change Extra.LayerPrepared (Window.axes key) _ B
  rw [Window.axes,v.length]
  exact ((u.reprice v active (b:=Forest.uplift r (planTo (Forest.request r p a t w) m))).trial (v.adjust active) m).fair

theorem measured (b : ForSet r t S G) (v : sign S w)
    (u : Mounted e s key R P)
    (cert : First (ask e s key R P) (endCost A (fun i : Fin p => a i.val) J S (readTree r t)) L)
    (h : Feasible A (fun i : Fin p => a i.val) (readTree r t) J S) (lim : G.Maxima A (fun i : Fin p => a i.val) (readTree r t) J S f) [Fintype H] (le : 2*M ≤ L) :
    (fun i : Fin (count t+1) => Branched.measure (((Forest.request r p a t w),key) : Branched.Job F) M i.val) = G.width S (fun i => min M (f i)) := by
  have c : charges S (readTree r t) (readTree r (Forest.planTo (Forest.request r p a t w) M).2.2.2.2) (Stroke.uplift S (Forest.uplift r (Forest.planTo (Forest.request r p a t w) M))) M :=
    fun i => b.price_to (M:=M) (p:=p) (a:=a) v i.val
  have j : Bounds A (fun i : Fin p => a i.val) (readTree r (Forest.planTo (Forest.request r p a t w) M).2.2.2.2) J S
      (fun i => quoteAt M (Branched.reports (((Forest.request r p a t w),key) : Branched.Job F) M i.val.val) - 4*(M:ℤ)) := u.clipped (b:=Forest.uplift r (Forest.planTo (Forest.request r p a t w) M)) (L':=readTree r (Forest.planTo (Forest.request r p a t w) M).2.2.2.2) (M₀:=M) v cert c le
  rw [show readTree r (Forest.planTo (Forest.request r p a t w) M).2.2.2.2 =
    G.move (readTree r t) (fun k => testBounds r t M w k.val) from b.motion _] at j
  have e := mapped (M:=M) (p:=p) (a:=a) b v (reports (((Forest.request r p a t w),key) : Branched.Job F) M)
  funext i
  rw [Locations.width]
  split
  next t => exact floor_min e b.fits h (b.capped v M) j (lim _ t) t
  next t =>
    by_contra l
    have a := ((Locations.Limits.rows_iff e (k:=i) (Nat.pos_of_ne_zero l)).mp le_rfl).1
    exact l (Nat.eq_zero_of_le_zero (a.trans ((b.capped v M).selected _ t).le))


end NR15.Flag.Stroke
