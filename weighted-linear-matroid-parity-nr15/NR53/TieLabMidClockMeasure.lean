import NR53.TieLabMidTrialEntry
import NR53.TieLabFeedEnter
import NR53.RapidWalk
import NR53.WalkRank
import NR53.StreakWalk
import NR53.CountReload
import NR53.PrefixRefill
import NR53.TieLabFeedHandoff

/-! A recorded tape acts separately on the two colors, even before the empty pivot. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical

section
open Wedge.Spin Phys.Reader Phys.Reader.Collect.ByOwner Branched
open Ordinary Phase NR53.Repair.Actual.Forest
variable {F : Type} [Field F] [DecidableEq F] {r p h n : ℕ}
  {A : Mat F r p} {J V : Selection p} {S : Selection r}
  {w : Fin p → ℤ} {L : Prices r h} {d : ℕ} {v : Addr} {l : Answer}
  {τ : Reprice.Task (Ordinary.Name p S) n} {a : Layout p S n}
  {C K G D : Matrix (Fin n) (Fin n) F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)} {g : Fin n → Fin n}
  {z : Cabinet F} {x y : Tableau F} {κ κ' : Replace.Packet F}
  {H : Form F (Fin n → F)}
  {α β γ : Spin.Structure (Fin n)} {π P Q : Fin n → ℤ}
  {side : Fin n → Bool} {Y : FamilyOut F (Fin n)}
  {A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {heads labels : Mem ℕ} {i j : Fin n}
local notation "rc" => (Sum.inl : Fin p → Name p S)
open Postorder Postorder.Split Branched.Refill Branched.Rescan.Renew
open Phys.Reader.Collect.Balance
variable {old newer : Mem Bool} {cap : ℕ} {s : Raise.Batch F} {z' : Cabinet F}
  {C₀ : Matrix (Fin n) (Fin n) F}
open Contacts.Remap
variable {cuts : Postorder.Split.Table} {pos : Mem ℕ} {out : Raise.Done F}
  {ν : Reprice.Task (Ordinary.Name p S) n}
variable {file : Refill.File F} {pin : Fin n → Fin n}
  {G₀ : Fin n → FamilyOut F (Fin n)} {R : ℕ} {Z : Grid F}

theorem delta_internal [NeZero n]
    (z : Taped (orderTag n κ).Known false 0 β π P (Branched.signs side) Y B)
    (m : κ.1 = β.nodes) (k) (b : k < κ.1) :
    Internal side (changeAt (Old.pin n κ k) (Old.delta n κ k)) := by
  have v := z.colors (Nat.zero_le k) (by rw [zero_add,← m];exact b)
  obtain ⟨j,_,e,_,t⟩ := v
  change (κ.2.1.2 k).1 = j.val at e
  have q : Old.pin n κ k = j := by simp [Old.pin,e,j.isLt]
  intro i a h
  by_cases r : i = a
  · rw [r]
  simp only [changeAt,Matrix.add_apply,Matrix.one_apply_ne r,zero_add,
    Matrix.vecMulVec_apply] at h
  have g : Old.delta n κ k i ≠ 0 := left_ne_zero_of_mul h
  have d : a = j := by
    by_contra u
    simp [q,u] at h
  subst a
  have x : (orderTag n κ).col k i ≠ 0 := by simpa [Old.delta,q,Wedge.offset,axis,r,Ne.symm r] using g
  have y := (t _ x).2
  cases b₁ : side i <;> cases b₂ : side j <;> simp [Branched.signs,b₁,b₂] at y ⊢

theorem dual_internal [NeZero n]
    (z : Taped (orderTag n κ).Known false 0 β π P (Branched.signs side) Y B)
    (m : κ.1 = β.nodes) : Internal side (Retie.dual (mat B)) := by
  have p (k) (e : k ≤ κ.1) : Internal side (Retie.dual (Old.basis n κ k)) := by
    induction k with
    | zero =>
      have t : Retie.dual (Old.basis (F:=F) n κ 0) = 1 := by
        ext i j
        rw [Retie.dual_coefficient]
        change axis F i j = _
        simp [axis,Matrix.one_apply,Pi.single_apply,eq_comm]
      rw [t];exact internal_id _
    | succ k ih =>
      change Internal side (Retie.dual ((Old.advance n κ k).comp (Old.basis n κ k)))
      rw [Gauge.dual_comp,Old.advance,Old.delta,Old.shear_eq,Gauge.dual_change]
      exact (ih (Nat.le_of_succ_le e)).comp (delta_internal z m k e)
  rw [← Old.final_basis z m]
  exact p _ le_rfl

/-! Recover a full alternating rectangular representation from the physical linear map. -/
section
variable [NeZero n]

theorem full_change (M : (Fin n → F) →ₗ[F] (Fin n → F))
    (K : Matrix (Fin n) (Fin n) F) :
    Uncut.change K M = transport (Retie.dual M) K := by
  rw [← transport_change]
  have q : Matrix.toLin' (Retie.dual M)ᵀ = M :=
    LinearMap.ext fun x => Retie.dual_apply M x
  rw [q]

theorem uncover (u : Function.Injective M) (t : Internal side (Retie.dual M))
    (a : Alt C) (g : ∀ i j, C i j ≠ 0 → side i ≠ side j) :
    ∃ K, Alt K ∧ Graded K side Bool.not ∧ C = Uncut.change K M := by
  let D := Retie.dual M
  have v : Preserves D⁻¹ side side := internal_inverse t
  refine ⟨transport D⁻¹ C,transport_alt _ a,v.cross g,?_⟩
  have w : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (Retie.dual_unit u))
  rw [full_change,transport_comp]
  change C = transport (D*D⁻¹) C
  rw [w]
  simp [transport]

end

/-! Use the same physical tree and the same prices on the exterior of each old group. -/
set_option maxHeartbeats 600000 in
theorem roots_available [NeZero n]
    (q : (Repair.printed z).1.1 = n) (e : Proper n z)
    (v : View C (Recording.label τ) (piles n z) (currentPin n z) K
      (fun i => M (axis F i))) (inj : Function.Injective M)
    (a : Alt K) (clean : ∀ i j, currentPin n z i = currentPin n z j → K i j = 0)
    (b : ∀ i, TrueDepth (piles n z i))
    (s₀ : Separate (Set.range (Branched.layout τ).leg) (currentPin n z) (piles n z))
    (shelf : ∀ i, currentPin n z i = i →
      ∃ Q, Shelf (Branched.signs (shade n z)) (evalAt n z.1.1.1.2) (piles n z)
        i {j | currentPin n z j = i} Q)
    (par : ∀ i, tint (evalAt n z.1.1.1.2 (currentPin n z i)) = tint (evalAt n z.1.1.1.2 i))
    (alt : Alt C) (grade : ∀ i j, C i j ≠ 0 → shade n z i ≠ shade n z j) :
    ∃ G, Roots (Recording.label τ) (currentPin n z) (shade n z)
      (evalAt n z.1.1.1.2) (piles n z) G M ∧
      C = Uncut.change G M ∧ ∀ i j, currentPin n z i ≠ currentPin n z j → G i j = K i j := by
  choose! P h using shelf
  obtain ⟨α,Y,B,h₀,_,_,_,_,k,w,_⟩ := Collect.ByOwner.sample_full (T:=P)
    (Reader.binary τ) v a clean b s₀.closed s₀.flat (Retie.sign_odd _) (shown q e)
    (fun _ x => h _ x.2)
  have f := dual_internal k.taped h₀
  rw [w] at f
  obtain ⟨G,o,j,l⟩ := uncover inj f alt grade
  have u : Uncut C (Recording.label τ) (piles n z) (currentPin n z) K G M :=
    ⟨v,inj,fun i j => congrFun (congrFun l i) j⟩
  exact ⟨G,⟨v.fixed,o,j,inj,by rw [← l];exact v.trees,fun i r => ⟨P i,h i r⟩,b,par⟩,l,
    fun _ _ y => u.exterior y⟩

/-! Recover each pair label and the signs of the physical rows directly from the initial data. -/
section
open Substitute.Pool Phys.Uncut Phys.Uncut.Timeline.Track
variable {c : Fin p → ℤ} {solver : Sparse.Input F → Sparse.Stage F}
  {op : Sparse.Diagonal F} {T : ℕ} {a₀ : Pencil F} {Y₀ : Atlas F}
variable {U H₀ : Type} [Fintype U]
  {F₀ : Family F (Fin n) U} {R₀ : Hubs F₀ H₀}
  {P₀ : H₀ → FamilyOut F (Fin n)} {f : Fin n → Prop}
  {m : Fin n → Fin n} {g₀ : ↥S → Fin n} {b : Depot F}

def places (r p : ℕ) (b : Depot F) (v : Addr) (l : Answer) : Restart.Labels :=
  ((b.1.1.1.1.1,p,r),v,b.1.1.1.2.1,l.2)

def rootsOf (r p : ℕ) (b : Depot F) (v : Addr) (l : Answer) :=
  tab 0 b.1.1.1.1.1 (places r p b v l).old

theorem stored_roots (e : Filed τ C π b) (t : Branched.Names (Branched.layout τ) v)
    (o : Masks l J S) (i : Fin n) :
    rootsOf r p b v l i.val = (Recording.label τ i).val := by
  have w : Restart.Locates (places r p b v l) (Branched.layout τ)
      (Restart.injectName τ (Subset.refl _)) :=
    ⟨e.length,rfl,rfl,t,o.one,fun _ _ => rfl,fun _ => rfl,fun _ => e.head _⟩
  rw [rootsOf,tab_in _ _ (i.isLt.trans_eq e.length.symm)]
  obtain ⟨⟨a,j⟩,rfl⟩ := τ.place.surjective i
  have f := w.owner a j
  have y (k) : Restart.injectName τ (Subset.refl _) (a,k) = τ.place (a,k) := by
    cases a <;> rfl
  rw [y,y] at f
  rw [f,Recording.label,show τ.name (τ.place (a,j)) = a by simp [Reprice.Task.name]]
  rfl

def Exterior (g : Fin n → Fin n) (π : Fin n → ℤ) (K : Matrix (Fin n) (Fin n) F) :=
  ∀ i j, g i ≠ g j → K i j ≠ 0 → 0 ≤ π i + π j

theorem painted_chart (e : Filed τ C π b)
    (t : InSync (Branched.layout τ) C π x) :
    readColors n x = shade n (start b 0) := by
  have w : Branched.signs (readColors n x) = Branched.signs (shade n (start b 0)) :=
    t.axes.trans e.trace.paint.symm
  funext i
  have g := congrFun w i
  cases u : readColors n x i <;> cases v : shade n (start b 0) i <;>
    simp [Branched.signs,u,v] at g ⊢

/-! A chart with an exterior view also yields the full table and a legal exterior. -/
theorem from_stack [NeZero n] (u : Stacked R₀ z P₀)
    (e : ∃ y, View C (Recording.label τ) (piles n z) (currentPin n z) (entries n z) y)
    (d : ∀ i, TrueDepth (piles n z i))
    (t : Separate (Set.range (Branched.layout τ).leg) (currentPin n z) (piles n z))
    (a : Alt C) (s₀ : Graded C (shade n z) Bool.not) :
    Proper n z ∧ ∃ K M, Roots (Recording.label τ) (currentPin n z) (shade n z)
      (evalAt n z.1.1.1.2) (piles n z) K M ∧ C = Uncut.change K M ∧
      Exterior (currentPin n z) (evalAt n z.1.1.1.2) K := by
  have q := u.root.data
  have y := Phys.printed q
  obtain ⟨x,h⟩ := e
  have e₀ : Proper n z := by intro i;rw [y.1];exact q.hub i
  have r₀ : ∀ i, currentPin n z i = i →
      ∃ Q, Shelf (Branched.signs (shade n z)) (evalAt n z.1.1.1.2) (piles n z)
        i {j | currentPin n z j = i} Q := by
    rw [y.1]
    intro i t
    have f : {j | Wedge.home R₀ j = i} = {j | R₀.ofAxis j = R₀.ofAxis i} := by
      ext j
      exact (show Wedge.home R₀ j = i ↔ R₀.ofAxis j = R₀.ofAxis i from by rw [← home_iff,t])
    rw [f]
    refine ⟨P₀ (R₀.ofAxis i),?_⟩
    have b := u.saved (R₀.ofAxis i)
    rw [show R₀.hub (R₀.ofAxis i) = i from t] at b
    exact b
  have j₀ : ∀ i j, currentPin n z i = currentPin n z j → entries n z i j = 0 := by
    rw [y.1,y.2]
    exact fun i j m => u.clean _ _ ((home_iff _ _ _).mp m)
  have v : View C (Recording.label τ) (piles n z) (currentPin n z) (entries n z)
      (fun i => colsMap x (axis F i)) := by simp only [colsMap_axis];exact h
  obtain ⟨K,g,w,o⟩ := roots_available q.length e₀ v (columns_injective h r₀ d)
    (by rw [y.2];exact F₀.form) j₀ d t r₀ (by rw [y.1];exact u.root.same) a (graded_off s₀)
  refine ⟨e₀,K,_,g,w,?_⟩
  intro i j r b
  rw [o _ _ r,y.2] at b
  exact u.root.pair i j b

/-! Obtain the exact input certificate from the restored chart and its aligned visible pairs. -/
set_option maxHeartbeats 900000 in
theorem from_source [NeZero n] (u : Branched.Source A (markedCost c (chosen p old)) J S τ C π b)
    (k : Branched.Chart A (markedCost c (chosen p old)) J S L b R₀ P₀ f m g₀)
    (h₀ : Holds A (markedCost c (chosen p old)) L J S (Branched.layout τ) b.1.1.1.1.2 v l x)
    (t : InSync (Branched.layout τ) C π x)
    (w : Quotes.Exact n (start b 0) x.2)
    (ord : Bands.Ordered n (start b 0)) (sums : ∀ i : Fin n, Pile.Sums i.val (b.2 i.val))
    (obs : Observe J (chosen p old) (chosen p newer))
    (o : Sees (start b 0) (Branched.layout τ) old newer T cap) :
    let z := start b 0
    ∃ K M, Challenge τ A c L J l v z.1.1.1.1.1.2 old newer (rootsOf r p b v l) T cap z x K M ∧
      Exterior (currentPin n z) (evalAt n z.1.1.1.2) K := by
  have q := k.stack.root.data
  have y := u.filed.trace
  have s : Separate (Set.range (Branched.layout τ).leg) (currentPin n (start b 0))
      (piles n (start b 0)) := by
    refine ⟨?_,u.flat_other k⟩
    rw [(Phys.printed q).1]
    intro i
    rw [u.real_part k,u.real_part k,Wedge.home,R₀.own]
  have r₀ := painted_chart u.filed t
  have g : Graded C (shade n (start b 0)) Bool.not := by
    obtain ⟨_,_,_,a,_⟩ := h₀.form
    have y₀ : readColors n x = _ := funext a.color
    rw [← t.fields,← r₀,y₀,same_board a]
    exact a.graded
  obtain ⟨p₀,K,M,f₀,v₀,e⟩ := from_stack k.stack y.physical y.depth s u.base.alt g
  exact ⟨K,M,⟨q.length,rfl,q.bound,p₀,f₀,s,ord,sums,stored_roots u.filed h₀.names h₀.mask,
    funext w,r₀,t.fields.trans v₀,h₀,t.axes.symm ▸ t.pair,obs,o⟩,e⟩

end

end

/-! Bound the initial run count and depth using the indexed write history. -/
section
variable {F U H Y : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {E : A.Resolution}
  {q : Fin n → Y} {K D : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} {t : U → F} {i j : Fin n} {k : H}
variable [DecidableEq F] {P₀ : H → FamilyOut F (Fin n)}
  {z z' : Cabinet F} {d P Q : Fin n → ℤ} {α : ℤ}
  {J G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {color : Fin n → Bool}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {h : Fin n → Pile F} {l : Fin n → Fin n} {s p f : Fin n → ℤ}
  {C : Matrix (Fin n) (Fin n) F} {L : Set (Fin n)} {y : Fin n → Fin n → F}
  {X : Type} {τ : Reprice.Task X n}
variable {R T : ℕ}
variable {c : Fin n → Bool} {β : Fin n → F} {g : Fin n → Fin n} {b : Bool}
variable {r : Layer F n} {h' : Fin n → Pile F} {w : Fin n → Bool}
  {D₀ : Plate F n} {P₁ : FamilyOut F (Fin n)} {m : ℕ}
variable {a k₀ : ℕ} {v v' : Grid F} {e : Segment} {y₀ y₁ : Atlas F}
  {z₀ : Cabinet F} {ξ ξ' : ℕ → Fin n → F}
  {book book' : Mem Segment}
variable {S : Outline F n} {f₀ : Fin n → ℕ}
open Phys.Bands Branched.Rescan
variable {δ δ' : Fin n → ℕ} {x₀ x₁ : Pencil F}

section

structure Measured (n k : ℕ) (z : Cabinet F) : Prop where
  order : Bands.Ordered n z
  sums : ∀ i : Fin n, Pile.Sums i.val (piles n z i)
  depth : ∀ i : Fin n, (piles n z i).2.1 ≤ 10*n + k*((n+1)*n+n)
  runs : Phys.Reader.Collect.runs n (Roll.layer z) ≤ (10+8*k)*n

open Branched Branched.Refill
variable {file : Refill.File F}

theorem initial_runs (w : file.width = n) (Z : Grid F) (R : ℕ) :
    Phys.Reader.Collect.runs n (Roll.layer (deck file R Z)) ≤ file.count := by
  subst n
  refine (Phys.Reader.Collect.runs_mass _ _).trans
    (le_trans (le_of_eq ?_) (Restart.loaded_total file file.count))
  change (∑ i : Fin file.width, Pile.leads (file.towers i.val) i.val (file.heads i.val)) = _
  refine sum_congr rfl (fun i _ => ?_)
  simp only [Refill.File.towers,Refill.File.heads,Refill.File.line,tab_in _ _ i.isLt]

theorem initial_measure {Z : Grid F} (w : file.width = n)
    (a : Bands.Ordered n (deck file R Z)) (v : file.count ≤ 10*n) :
    Measured n 0 (deck file R Z) := by
  refine ⟨a,fun i => sums_towers _ (i.isLt.trans_eq w.symm),?_,?_⟩
  · intro i
    change (file.towers i.val).2.1 ≤ _
    have b := i.isLt.trans_eq w.symm
    rw [Refill.File.towers,tab_in _ _ b,Refill.File.line,tab_in _ _ b]
    exact (Renew.Feed.depth_size _ _ _).trans (v.trans (Nat.le_add_right _ _))
  simpa using (initial_runs w Z R).trans v

end

/-! Order, running sums, compressed run counts and height along one returned level. -/
theorem Measured.walk {k : ℕ} (e : Measured n k z)
    (w : Front.Walk A z P₀ z') : Measured n (k+1) z' := by
  refine ⟨e.order.walk w,w.sums e.sums,?_,?_⟩
  · intro i
    have h := (w.height i).trans (add_le_add (e.depth i) le_rfl)
    exact h.trans_eq (by ring)
  exact w.runs_bound.trans ((add_le_add e.runs le_rfl).trans_eq (by ring))

theorem Eligible.measured {k : ℕ} (w : Eligible r τ e z v R T K M x)
    (b₀ : Measured n k z) : Measured n (k+1) (climbUp (z,v) R T e).1 := by
  obtain ⟨_,_,_,_,_,_,_,_,h₀⟩ := w.primed
  let a := turn z v R T e
  have m : Measured n k a := ⟨b₀.order,b₀.sums,b₀.depth,b₀.runs⟩
  have b := Front.walk h₀.ready
  have y : Measured n (k+1) (sweep (a,v)).1 := by
    rw [sweep,sweep_fst b le_rfl]
    exact m.walk b
  exact ⟨y.order,y.sums,y.depth,y.runs⟩

end

end NR53.Repair.Actual.Middle
