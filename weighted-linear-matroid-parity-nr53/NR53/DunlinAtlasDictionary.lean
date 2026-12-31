import NR53.DunlinChoiceClosed
import NR53.DunlinRealRow
import NR53.WideLabLedgerDerived
import NR53.DunlinChainMoves
import NR53.DunlinRouteInside
import NR53.DunlinRouteDivide
import NR53.WideLabLedgerOrient
import NR53.WideLabUpperHidden
import NR53.PivotLayout
import NR53.Prices
import NR53.DunlinChoicePaired
import NR53.DunlinRecoverReady

/-! Selecting an upper exchange chooses precisely the visible pairs. Exterior singletons are retained by the same layout. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger
section
open Matrix Finset Module Skew
open scoped Classical
variable {F V : Type} [Field F] [DecidableEq F]
  {n m t : ℕ} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m}
  {g h : V} {l l' : List V} {B : Base V n} {D D' : V → Act F n}
  {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {L S : Set (Fin n)} {a b i j : Fin n} {p s : Fin n → ℤ}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {A Z : Form F (Fin n → F)} {G R : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
variable {H : Form F (Fin m → F)} {Y : List (Fin m)}
  {x : Ext F (Fin n → F)} {X : List (Fin n)}
open Crop
variable [Fintype V] {c : Upper (Fin m)}
  {ρ : Fin m → Fin m} {π χ p₀ s₀ : Fin m → ℤ}
  {k j₀ : Fin m}
variable {E E' B₀ B₁ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {z : Ext F (Fin m → F)} {W Y₀ Y₁ : List (Fin m)}
  {M N : Form F (Fin m → F)} {φ : Fin m → Fin m} {w b₁ : ℤ}
  {Q : FamilyOut F (Fin m)}
open NR53.Branched
open scoped symmDiff
variable {r p₁ : ℕ} {S T : Selection r} {J V₀ : Selection p₁}
  {τ : Reprice.Task (Ordinary.Name p₁ S) m}
  {τ' : Reprice.Task (Ordinary.Name p₁ T) t}
  {a₀ : Layout p₁ S m} {K : Mat F r p₁}
  {G₀ G₁ : Ext F (Fin t → F) ≃ₗ[F] Ext F (Fin t → F)}
variable {i₀ : Fin m} {δ₀ : Fin n → ℤ} {d₀ : ℕ} {L₀ : Prices r d₀}
  {costs : Fin p₁ → ℤ} {K₀ K₁ : Selection p₁}

section
open Phys Phys.Reader Refill
variable [DecidableEq V] {Γ : V → Spin.Structure (Fin m)} {β : Spin.Structure (Fin m)}
  {S₀ : Finset V} {root : Fin m → Fin m} {Z₀ : List (Fin m)}

theorem Filled.visible (a : Filled Γ c β S₀) (d : c.Separate)
    (h : c.Changed ρ φ Y) (pairs : β.Pairs (Restart.eitherWay τ))
    (sub : ∀ i ∈ Y, i ∈ c.zone) :
    ∃ V₀, ∀ i, i ∈ (Branched.layout τ).order V₀ ↔ i ∈ Y ∧ i ∉ c.hidden := by
  let Z := Y.filter (fun i => decide (i ∉ c.hidden))
  have f (i : Fin m) : i ∈ Z ↔ i ∈ Y ∧ i ∉ c.hidden := by simp [Z]
  obtain ⟨X,u,y⟩ := (a.visible_closed d h (fun i _ => f i)).choose
  obtain ⟨V₀,m⟩ := Restart.picked_both pairs u
  refine ⟨V₀,fun i => ?_⟩
  rw [← m,y,f,← a.zone]
  exact ⟨And.right,fun w => ⟨sub i w.1,w⟩⟩

theorem Filled.visible_used (a : Filled Γ c β S₀) (d : c.Separate)
    (h : c.Changed ρ φ Y) (pairs : β.Pairs (Restart.eitherWay τ))
    (sub : ∀ i ∈ Y, i ∈ c.zone) (out : ∀ i ∈ W, i ∉ c.zone)
    (w : ∀ i, i ∈ W ↔ i ∈ (Branched.layout τ).cuts T) :
    ∃ V₀, ∀ i, i ∈ (Branched.layout τ).used V₀ T ↔ i ∈ Y++W ∧ i ∉ c.hidden := by
  obtain ⟨V₀,p⟩ := a.visible d h pairs sub
  refine ⟨V₀,fun i => ?_⟩
  rw [Layout.used,List.mem_append,p,← w,List.mem_append]
  have n : i ∈ W → i ∉ c.hidden := fun m e => out _ m (c.hidden_subset e)
  tauto

end

/-! The price of one virtual reversal is the difference of the two current offsets. The unknown common stretching length cancels. -/
theorem Synced.turn_cost (d : Synced e B D c ρ π χ)
    (d' : ∀ g, B.legal g (D' g)) (u : ∀ i, p (e i) = π i) (g : V) :
    weight p (Upper.turn (D g).pin (D' g).pin) = amounts B D' g - amounts B D g := by
  obtain ⟨m,β,_,r⟩ := d.hit g
  unfold amounts
  rw [← Upper.turn_price _ _ _ _ m]
  apply Rule.reweight
  intro i h
  have q := in_turn d.valid d' h
  obtain ⟨j,rfl⟩ := r.reach q
  exact (u j).trans (r.fee j ((r.zone j).mp q))

theorem Synced.turns_cost (d : Synced e B D c ρ π χ)
    (d' : ∀ g, B.legal g (D' g)) (u : ∀ i, p (e i) = π i) (h : l.Nodup) :
    weight p (turns D D' l) =
      (∑ g ∈ l.toFinset, amounts B D' g) - ∑ g ∈ l.toFinset, amounts B D g := by
  induction l with
  | nil => simp [turns,weight]
  | cons g l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp h
    have n : g ∉ l.toFinset := by simpa
    rw [turns,BlockStep.append_cost,d.turn_cost d' u,ih b,List.toFinset_cons,
      sum_insert n,sum_insert n]
    omega

/-! Pass from stored addresses to current prices once. The sum is independent of the number and order of compressed axes. -/
theorem Change.hidden_cost (d : Synced e B D c ρ π χ) (y : Change e B D D' H Y)
    (d' : ∀ g, B.legal g (D' g)) (m₀ : l.Nodup) (t₀ : l.toFinset = univ) :
    ∃ Z : List (Fin m), Z.Nodup ∧ (∀ i, i ∈ Z ↔ i ∈ Y ∧ i ∈ c.hidden) ∧
      weight π Z = (∑ g, amounts B D' g) - ∑ g, amounts B D g := by
  have all (g : V) : g ∈ l := List.mem_toFinset.mp (t₀.symm ▸ mem_univ g)
  obtain ⟨Z,v,r,h⟩ := y.preimage d d' m₀ all
  refine ⟨Z,r,h,?_⟩
  let p := Function.extend e π (fun _ => 0)
  have u (i : Fin m) : p (e i) = π i := e.injective.extend_apply _ _ _
  have g := d.turns_cost d' u m₀
  rw [t₀,← v,weight,List.map_map,show p ∘ e = π from funext u] at g
  exact g

/-! The virtual word splits into an ordinary real word with signed pair fees and a telescoping sum for hidden cells. -/
theorem Change.total_cost (d : Synced e B D c ρ π χ) (y : Change e B D D' H Y)
    (d' : ∀ g, B.legal g (D' g)) (m₀ : l.Nodup) (t₀ : l.toFinset = univ)
    (nodup : (Y++W).Nodup) (out : ∀ i ∈ W, i ∉ c.zone)
    (s : Y₀.Nodup) (v : ∀ i, i ∈ Y₀ ↔ i ∈ Y++W ∧ i ∉ c.hidden)
    (δ₀ : Fin n → ℤ) :
    weight π (Y++W) = (∑ g, amounts B D' g) - (∑ g, amounts B D g) +
      weight (blend e c δ₀ π) Y₀ := by
  obtain ⟨Z,q,k,h⟩ := y.hidden_cost d d' m₀ t₀
  have r := split_perm nodup out s v q k
  have f : weight π (Y++W) = weight π (Z++Y₀) := List.Perm.sum_eq (r.map π)
  have eq : weight (blend e c δ₀ π) Y₀ = weight π Y₀ :=
    Rule.reweight _ _ _ (fun i u => blend_ordinary ((v i).mp u).2)
  rw [f,BlockStep.append_cost,h,eq]

/-! Real leaf fees are frozen in hidden cells. On visible cells the new chart uses precisely the signs of the reversed real word. -/
theorem blend_rotate
    (v : ∀ i, i ∈ Y₀ ↔ i ∈ Y++W ∧ i ∉ c.hidden) :
    blend e c δ₀ (twist (Y++W) π) = twist Y₀ (blend e c δ₀ π) := by
  funext i
  by_cases h : i ∈ c.hidden
  · simp only [twist,v,blend_hidden h,h,not_true,and_false,ite_false]
  · simp only [twist,v,blend_ordinary h,h,not_false_eq_true,and_true]

theorem blend_crop {c' : Upper (Fin t)} (d : UpperFrame f c c') :
    blend (f.trans e) c' δ₀ (π ∘ f) = blend e c δ₀ π ∘ f := by
  funext i
  by_cases h : f i ∈ c.hidden
  · rw [blend_hidden (d.hidden.mpr h),Function.comp_apply,blend_hidden h];rfl
  · rw [blend_ordinary (mt d.hidden.mp h),Function.comp_apply (f:=blend e c δ₀ π),
      blend_ordinary h];rfl

theorem real_prices {c' : Upper (Fin t)}
    (d : UpperFrame f c c') (rates : Rates a₀ J costs L₀ (blend e c δ₀ π))
    (sub : T ⊆ S) (v : ∀ i, i ∈ a₀.used V₀ T ↔ i ∈ Y++W ∧ i ∉ c.hidden)
    (q : Restart.Maps τ' (a₀.restrict sub) f) :
    Rates (Branched.layout τ') (J ∆ V₀) costs L₀
      (blend (f.trans e) c' δ₀ (twist (Y++W) π ∘ f)) := by
  rw [blend_crop d,blend_rotate v]
  exact q.prices (rates.pivot V₀ sub)

/-! The two old and new real witnesses may differ on every hidden leaf. Their exact doubled costs suffice to apply the W.2 exchange lemma. -/
theorem reference_step
    (rates : Rates a₀ J costs L₀ (blend e c δ₀ π))
    (ref₀ : 2 * cost costs K₀ = 2 * cost costs J + ∑ g, amounts B D g)
    (ref₁ : 2 * cost costs K₁ = 2 * cost costs (J ∆ V₀) + ∑ g, amounts B D' g)
    (d : Synced e B D c ρ π χ) (y : Change e B D D' H Y)
    (d' : ∀ g, B.legal g (D' g)) (m₀ : l.Nodup) (t₀ : l.toFinset = univ)
    (nodup : (Y++W).Nodup) (out : ∀ i ∈ W, i ∉ c.zone)
    (v : ∀ i, i ∈ a₀.used V₀ T ↔ i ∈ Y++W ∧ i ∉ c.hidden)
    (exactFee : weight π Y + weight p₀ W = 0)
    (unit : ∀ i ∈ W, p₀ i = π i)
    (sub : T ⊆ S) (feas : Feasible K costs L₀ K₀ S) (basis : Completed K K₁ T) :
    Tight K costs L₀ K₀ S K₁ T ∧ Feasible K costs L₀ K₁ T := by
  have h := y.total_cost d d' m₀ t₀ nodup out (a₀.fresh _ _) v δ₀
  rw [BlockStep.append_cost,Layout.used,BlockStep.append_cost,rates.fee,fee_sum,
    rates.singles] at h
  rw [Rule.reweight W _ _ unit] at exactFee
  have q : Tight K costs L₀ K₀ S K₁ T := by
    refine ⟨basis,sub,?_⟩
    rw [slack_formula sub]
    omega
  exact ⟨q,feas.exchange q⟩

end

/-! The frozen lower proofs are recorded at the entry dimension. All lists and coordinate maps in this certificate are proof data. -/
section
open Matrix Finset Module Skew Crop NR53.Branched Wedge.Recover
open scoped Classical symmDiff
variable {F V : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V]
  {n m t r p h : ℕ} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m}
  {S T : Selection r} {J K J₀ J₁ : Selection p}
  {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) m}
  {τ' : Reprice.Task (Ordinary.Name p T) t}
  {D D' : V → Act F n} {c : Upper (Fin m)} {c' : Upper (Fin t)}
  {root ρ φ : Fin m → Fin m} {π χ q q' : Fin m → ℤ}
  {Q Q' : FamilyOut F (Fin m)} {β : Spin.Structure (Fin m)}
  {B₀ B₁ E : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {M N H : Form F (Fin m → F)}
  {Z W : List (Fin m)} {y : Ext F (Fin m → F)} {a b : ℤ}
  {G : Ext F (Fin t → F) ≃ₗ[F] Ext F (Fin t → F)}

structure Atlas (F V : Type) [Field F] [Fintype V] [DecidableEq V] (n r p : ℕ) where
  initial : Selection r
  task : Reprice.Task (Ordinary.Name p initial) n
  base : Base V n
  labels : V → Tagged F (Fin n) (Fin p)
  costs : Fin n → ℤ
  shape : V → Spin.Structure (Fin n)
  lower : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
  order : List V
  nodup : order.Nodup
  total : order.toFinset = univ
  data : Original base labels (Branched.ticket task) costs shape lower
  fibres : ∀ g, Phys.Reader.respects (Phys.Recording.label task) (shape g)
  colors : ∀ g, (shape g).uniform base.side

theorem Atlas.all (o : Atlas F V n r p) (g : V) : g ∈ o.order := by
  rw [← List.mem_toFinset,o.total]
  exact mem_univ _

/-! At a period boundary every possible completion is tested against the product of the current lower operators and the upper one. -/
section

structure Atlas.Sound (o : Atlas F V n r p) (A : Mat F r p) (w : Fin p → ℤ)
    (L : Prices r h) (J : Selection p)
    (τ : Reprice.Task (Ordinary.Name p S) m) (e : Fin m ↪ Fin n)
    (D : V → Act F n) (c : Upper (Fin m)) (root ρ : Fin m → Fin m)
    (π q χ : Fin m → ℤ) (Q : FamilyOut F (Fin m))
    (B₀ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F))
    (M : Form F (Fin m → F)) : Prop where
  leg : ∀ i, e ((Branched.layout τ).leg i) = (Branched.layout o.task).leg i
  path : Lineage o.base D
  synced : Synced e o.base D c ρ π χ
  names : UpperFile.Wave.Named τ c root
  labels : Refill.Labels root ρ c
  build : ∃ u, Upper.Build u c ρ π q χ Q B₀
  odd : ∀ i, χ i % 2 = 1
  uniform : c.uniform χ
  legal : Legal q χ M
  outside : ∀ i ∉ c.zone, q i = π i
  rates : Rates (Branched.layout τ) J w L (blend e c o.costs π)
  real : ∀ E, Tracks e (chain o.base o.lower D o.order) E →
    Branched.Represents A J S (Branched.layout τ) (row M B₀ E)

def Atlas.offset (o : Atlas F V n r p) (D : V → Act F n) : ℤ := ∑ g, amounts o.base D g

variable {o : Atlas F V n r p}

theorem Atlas.Sound.unit
    (u : o.Sound A w L J τ e D c root ρ π q χ Q B₀ M) (i : ↥S) :
    q ((Branched.layout τ).unit i) = blend e c o.costs π ((Branched.layout τ).unit i) := by
  have v : (Branched.layout τ).unit i ∉ c.zone := by
    rw [u.names.zone]
    exact Restart.unit_out _ _
  rw [u.outside _ v,blend_ordinary (mt (fun h => c.hidden_subset h) v)]

end

/-! Every folded search admits one dictionary with all three properties needed in the next step. Its product is tracked, its ordinary leaves are real pairs, and its zero-price queries recover the virtual root. -/
section
variable {o : Atlas F V n r p}

set_option maxHeartbeats 950000 in
theorem Atlas.Sound.dictionary (u : o.Sound A w L J τ e D c root ρ π q χ Q B₀ M) :
    ∃ E, ∃ Γ : V → Spin.Structure (Fin m), ∃ β, Tracks e (chain o.base o.lower D o.order) E ∧ Filled Γ c β univ ∧
      β.Pairs (Restart.eitherWay τ) ∧ β.uniform (blend e c o.base.side χ) ∧
      Ready β c.hidden (blend e c o.costs π) (blend e c o.base.side χ) q χ
        (o.offset D) (∑ g, weights o.base D g) Q (E.trans B₀) := by
  obtain ⟨_,b⟩ := u.build
  obtain ⟨j,d,Γ,R,z⟩ := o.data.current u.path u.synced
  obtain ⟨β,h,v⟩ := z.surface u.synced b u.odd o.nodup o.total
  have m := h.oriented b.separate u.uniform (fun g => (z.shape g).uniform (o.colors g))
    (u.synced.hinged b o.data.odd u.odd o.costs)
  have a := h.aligned b.separate u.labels u.names
    (fun g _ => old_order (o.fibres g) (z.shape g) u.leg)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,r,_⟩ := v.semantics.complete
    (blend_odd o.data.odd u.odd e c) h.off m u.legal
  exact ⟨_,Γ,β,z.tracked o.order,h,both_pairs a r.build,m,v.semantics⟩

theorem Atlas.Sound.basis (u : o.Sound A w L J τ e D c root ρ π q χ Q B₀ M) :
    ∃ K, Completed A K S ∧ 2 * cost w K = 2 * cost w J + o.offset D := by
  obtain ⟨E,Γ,β,t,d,g,a,v⟩ := u.dictionary
  obtain ⟨K,b,h,_⟩ := Restart.reference_exists g (d.zone.symm.trans u.names.zone) v
    (blend_odd o.data.odd u.odd e c) d.off a u.legal u.rates u.unit (u.real E t)
  exact ⟨K,b,h⟩

theorem Atlas.Sound.used (u : o.Sound A w L J τ e D c root ρ π q χ Q B₀ M)
    (v : c.Changed ρ φ Z) (s : ∀ i ∈ Z, i ∈ c.zone) (out : ∀ i ∈ W, i ∉ c.zone)
    (y : ∀ i, i ∈ W ↔ i ∈ (Branched.layout τ).cuts T) :
    ∃ Y, ∀ i, i ∈ (Branched.layout τ).used Y T ↔ i ∈ Z++W ∧ i ∉ c.hidden := by
  obtain ⟨_,_,_,_,d,g,_⟩ := u.dictionary
  obtain ⟨_,b⟩ := u.build
  exact d.visible_used b.separate v g s out y

end

end

end NR53.Wedge.Spin.Deferred.Ledger
