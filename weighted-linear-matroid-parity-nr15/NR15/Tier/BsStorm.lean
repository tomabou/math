import NR15.Tier.BpStorm
import NR15.Visible.Restore
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Spin.Deferred Branched Branched.Rescan.Period
open NR15 NR15.Root NR15.Watch NR15.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {κ κ' : Replace.Packet F} {i j t : Fin n} {b e k o l r d : ℕ}
  {z y : Cabinet F} {χ : Fin n → Bool} {p q π : Fin n → ℤ}
  {α : Spin.Structure (Fin n)} {γ : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f : Fin n → Fin n} {X : Set (Fin n)} {μ : Mem Bool}

open Phys.Bands

variable {T : ℕ} {δ r₀ : Fin n → ℕ}

open Spin.Deferred.Nested
variable {J K : Matrix (Fin n) (Fin n) F} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {root : Fin n → Fin n}


open NR53.Branched.Rescan
namespace Pinnacle.Express
open NR53.Wedge.Spin.Deferred.Nested.Cut
variable {i₀ j₀ : Fin n} {N H a : ℕ} {Δ : Set (Fin n)}


/-- Duration of the slots too heavy to use as a direct sparse update. -/
def burden (n N H b : ℕ) [NeZero n] (κ : Replace.Packet F) (χ : Fin n → Bool)
    (Z : Set (Fin n)) (i : Fin n) :=
  ∑ k ∈ Finset.range κ.1, if i ∈ Old.area n κ k ∧
    (N*b < mass (Slice.sort N H b) χ (Old.area n κ k) ∨ ¬ Disjoint (Old.area n κ k) Z) then
    (κ.2.1.2 k).2.2.2.1.toNat else 0

theorem reach_slot (u : Charted n κ χ z)
    (v : Fallen n z T y δ) (p : burden n N H b κ χ X i ≤ T)
    (c : ∀ o < κ.1, i ∈ Old.area n κ o → aboveSlot κ i o ≤ aboveSlot κ i k →
      N*b < mass (Slice.sort N H b) χ (Old.area n κ o) ∨ ¬ Disjoint (Old.area n κ o) X)
    (r : k < κ.1) (h : i ∈ Old.area n κ k) :
    aboveSlot κ i k < δ i := by
  refine reached v.ready (v.valid i) (m:=aboveSlot κ i k+1)
    ⟨u.above_lt r h,le_trans ?_ p⟩
  have e (d : ℕ) (l : d ∈ Finset.range (aboveSlot κ i k+1)) :
      ∃ o, o < κ.1 ∧ i ∈ Old.area n κ o ∧ d = aboveSlot κ i o :=
    u.reverse_event ((mem_range.mp l).trans_le (u.above_lt r h))
  choose! f hf using e
  unfold burden pathLength
  apply Finset.sum_le_sum_of_injOn f
  · intro a h b g t
    exact (hf a h).2.2.trans ((congrArg (aboveSlot κ i) t).trans (hf b g).2.2.symm)
  · exact image_subset_iff.mpr fun a h => mem_range.mpr (hf a h).1
  · intro a b
    obtain ⟨s,t,r⟩ := hf a b
    have m := c (f a) s t (r ▸ Nat.le_of_lt_succ (mem_range.mp b))
    rw [ite_eq_left (And.intro t m)]
    exact le_of_eq ((congrArg (Branched.Rescan.Period.lengthAt (z.2 i.val)) r).trans (u.duration_at s t))
  exact fun _ _ _ => Nat.zero_le _

theorem roots_parallel (v : Roots root (currentPin n y) χ p (piles n y) K M)
    (h : currentPin n y i = currentPin n y j) : depthOf y i = 0 ↔ depthOf y j = 0 := by
  rw [depthOf,depthOf,← (v.valid i).head,← (v.valid j).head,
    v.top_size i,v.top_size j,h]

theorem tip_last (u : Fallen n z T y δ) (v : Anchored root y) (h : depthOf y i = 0) :
    currentPin n y i = root i := by
  apply Fin.ext
  have q := v i
  rw [pointed,savedName,ite_eq_left (show 0 = (y.2 i.val).2.1 from h.symm)] at q
  exact (u.clear i).symm.trans q

theorem cluster_case {χ' : Fin n → Bool}
    (u : Charted n κ χ z) (v : Fallen n z T y δ) (w : Anchored root y)
    (t : Roots root (currentPin n y) χ' p (piles n y) K M) (i : Fin n) :
    cluster y i ⊆ {j | root j = root i} ∨ ∃ k < κ.1,
      i ∈ Old.area n κ k ∧ δ i = aboveSlot κ i k ∧ cluster y i ⊆ Old.area n κ k := by
  by_cases hi : depthOf y i = 0
  · left
    intro j h
    exact (tip_last v w ((roots_parallel t h).mpr hi)).symm.trans
      ((show currentPin n y j = currentPin n y i from h).trans (tip_last v w hi))
  right
  have b := v.height i
  obtain ⟨k,r,g,a⟩ := u.reverse_event (show δ i < depthOf z i by omega)
  refine ⟨k,r,g,a,fun j h => ?_⟩
  have p : depthOf y j ≠ 0 := mt (roots_parallel t h).mp hi
  have e := v.synchronized h
  obtain ⟨w₀,t₀⟩ := v.lines
  apply u.coincide r g
  · have := v.height j; omega
  rw [← u.level_at r g,← a]
  exact (t₀.common i j (Eq.symm h)).2.2 _ le_rfl |>.symm

end Pinnacle.Express
end NR53.Repair.Actual.Middle.Veil

end
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Spin.Deferred Branched Branched.Rescan.Period
open NR15 NR15.Root NR15.Watch NR15.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {κ κ' : Replace.Packet F} {i j t : Fin n} {b e k o l r d : ℕ}
  {z y : Cabinet F} {χ : Fin n → Bool} {p q π : Fin n → ℤ}
  {α : Spin.Structure (Fin n)} {γ : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f : Fin n → Fin n} {X : Set (Fin n)} {μ : Mem Bool}

open Phys.Bands

variable {T : ℕ} {δ r₀ : Fin n → ℕ}

open Spin.Deferred.Nested
variable {J K : Matrix (Fin n) (Fin n) F} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {root : Fin n → Fin n}


open NR53.Branched.Rescan
namespace Pinnacle.Express
open NR53.Wedge.Spin.Deferred.Nested.Cut
variable {i₀ j₀ : Fin n} {N H a : ℕ} {Δ : Set (Fin n)}

open NR15.Root.Mid Branched.Restart Period.Bound
open Lobby Glass
variable {c : Upper (Fin n)} {p₁ m₀ : ℕ} {S S₀ : Selection m₀}
    {task : Reprice.Task (Ordinary.Name p₁ S₀) n} {sub : S ⊆ S₀}
    {B₀ : Branched.Layout p₁ S n} {ρ : Fin n → Fin n}


theorem covers_old (u : Charted n κ χ z)
    (v : Fallen n z T y δ)
    (p : burden n N H b κ χ X i ≤ T)
    (r : k < κ.1) (h : i ∈ Old.area n κ k) (e : δ i = aboveSlot κ i k) :
    mass (Slice.sort N H b) χ (Old.area n κ k) ≤ N*b ∧ Disjoint (Old.area n κ k) X := by
  by_contra! d
  have g := reach_slot u v p (k:=k) ?_ r h
  · exact g.ne e.symm
  intro o t m f
  have a : k ≤ o := by
    by_contra! b
    have l := Charted.strict b m
    have := u.above_eq r h
    have := u.above_eq t m
    omega
  have s : Old.area n κ k ⊆ Old.area n κ o := fun _ j => (u.upper h j a t).mp m
  by_cases e : N*b < mass (Slice.sort N H b) χ (Old.area n κ k)
  · exact .inl (e.trans_le (mass_smaller N H b χ s))
  exact .inr (fun w => d (le_of_not_gt e) (w.mono_left s))

theorem light_terminal (u : Refill.Labels root ρ c) (e : c.Separate)
    (a : c.full.Pairs (mates B₀)) (v : c.uniform (signs χ))
    (g : c.FitsLeaves π (signs χ))
    (r : root (root i) = root i) (inside : root i ∈ c.zone) (h : i ∈ outside c)
    (s : X ⊆ {j | root j = root i}) (f : 4 ≤ b) (hw : H*H ≤ N) :
    X ⊆ c.zone ∧ Disjoint X c.hidden ∧ mass (Slice.sort N H b) χ X ≤ N*b := by
  have l : root i ∉ c.hidden := by
    intro y
    obtain ⟨t,α,v,x⟩ := Lobby.source y
    have p := (Lobby.named u v x).2
    rw [r] at p
    apply h.2
    exact v.below (by rw [← p]; exact rfl)
  obtain ⟨j,w,ne,b₁,_,_,_,d⟩ := Lobby.simple e u a v g inside r l
  have c₀ : X ⊆ ({root i,j} : Set (Fin n)) := by
    rw [← b₁]
    exact s
  refine ⟨fun _ b => ?_,Set.disjoint_left.mpr (fun _ b => ?_),?_⟩
  · rcases c₀ b with rfl|rfl
    · exact inside
    exact w
  · rcases c₀ b with rfl|rfl
    · exact l
    exact d
  have d₁ : #(X.toFinset) ≤ 2 := by
    refine le_trans (card_le_card (t:={root i,j}) ?_) (le_of_eq (card_pair ne.symm))
    simpa using c₀
  have d₂ : #(Bands.rows χ X) ≤ 2 := by
    refine le_trans (card_le_card ?_) d₁
    exact fun _ m => Set.mem_toFinset.mpr (mem_filter.mp m).2.1
  rw [count_mass]
  exact (Nat.add_le_add (Nat.mul_le_mul_right _ d₂) (Nat.mul_le_mul d₁ hw)).trans
    (by have := Nat.mul_le_mul_left N f;omega)

theorem illuminate {χ₂ : Fin n → Bool} (u : Charted n κ χ z)
    (v : Fallen n z T y δ) (w : Anchored root y)
    (t : Roots root (currentPin n y) χ₂ p (piles n y) K M)
    (e : Upper.Kept (orderTag n κ).Known true 0 c ρ π q (signs χ) P A₀) (o : κ.1 = c.nodes)
    (lab : Refill.Labels root ρ c) (a : c.full.Pairs (mates B₀)) (g : c.uniform (signs χ))
    (fit : c.FitsLeaves π (signs χ)) (id : ∀ i, root (root i) = root i)
    (h : i ∈ outside c) (f : 4 ≤ b) (hw : H*H ≤ N)
    (cost : burden n N H b κ χ c.hidden i ≤ T) :
    cluster y i ⊆ c.zone ∧ Disjoint (cluster y i) c.hidden ∧
      mass (Slice.sort N H b) χ (cluster y i) ≤ N*b := by
  rcases cluster_case u v w t i with leaf|⟨k,b₀,y₀,a',s⟩
  · exact light_terminal lab e.clean.build.separate a g fit (id i)
      (lab.inside e.clean.build h.1) h leaf f hw
  obtain ⟨light,away⟩ := covers_old u v cost b₀ y₀ a'
  have m : Old.area n κ k ⊆ c.zone := by
    exact fun _ r => e.taped.span.inside k (Nat.zero_le _) (by rw [zero_add,← o];exact b₀) _ r
  exact ⟨s.trans m,away.mono_left s,(mass_smaller _ _ _ _ s).trans light⟩

end Pinnacle.Express
end NR53.Repair.Actual.Middle.Veil
end
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Spin.Deferred Branched Branched.Rescan.Period
open NR15 NR15.Root NR15.Watch NR15.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {κ κ' : Replace.Packet F} {i j t : Fin n} {b k o l d : ℕ}
  {z y : Cabinet F} {χ : Fin n → Bool} {p q π : Fin n → ℤ}
  {α : Spin.Structure (Fin n)} {γ : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f : Fin n → Fin n} {X : Set (Fin n)} {μ : Mem Bool}

open Phys.Bands

variable {T : ℕ} {δ r₀ : Fin n → ℕ}

open Spin.Deferred.Nested
variable {J K : Matrix (Fin n) (Fin n) F} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {root : Fin n → Fin n}

open Branched.Reduce Branched.Reduce.Peel Branched.Rescan NR53.Repair.Actual.Forest

open NR53.Repair.Actual.Middle.Veil.Release
variable {m : Menu n} {τ : Account n} {φ g : Fin n → Fin n}
  {X₀ H₀ L : Set (Fin n)} {Y : Set (Fin n)} {side : Fin n → Bool}

variable {ν : Fin n → Prop} {χ' : Fin n → Bool}

variable {x : Tableau F}

open NR15.Cedar
variable {P' : FamilyOut F (Fin n)} {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' : Fin n → ℤ} {I : Set ℕ}

open NR15.Radius NR53.Branched.Refill NR53.Branched.Rescan.Renew
open NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
variable {h W r₁ p₁ : ℕ} {Λ : Selection r₁} {a₀ : Layout p₁ Λ n} {V : Grid F}
  {C D : Matrix (Fin n) (Fin n) F} {labels mates : Mem ℕ} {inc : Mem ℤ}
  {b₀ : Review.Data F}


open Prefixes
variable {w : Review.Data F} {solver : Sparse.Input F → Sparse.Stage F}
  {β : Spin.Structure (Fin n)} {G D₀ D₁ : Matrix (Fin n) (Fin n) F}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {O : Form F (Fin n → F)}
  {out : Raise.Done F} {file : Refill.File F} {z' : Cabinet F}

open NR15.Filtered
namespace Pinnacle

open Spin.Deferred.Nested.Cut
variable {N H R R' t₀ b₁ P₀ : ℕ} {η : Replace.Packet F} {G₀ : Fin n → FamilyOut F (Fin n)}
    {pin : Fin n → Fin n}


open NR15.Root.Mid Branched.Restart Period.Bound
variable {x₁ : Pencil F} {y₁ : Atlas F} {S₀ S : Selection r₁} {s : S ⊆ S₀}
    {task : Reprice.Task (Ordinary.Name p₁ S₀) n} {c ξ ζ : Upper (Fin n)}
    {Q P₁ P₂ : FamilyOut F (Fin n)}
    {E E₁ E₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {A O₁ : Wedge.Form F (Fin n → F)} {σ : Fin n → ℤ}
    {z₀ : Shelf F} {U V₀ W₀ : Grid F} {D' : Postorder.Split.Table} {p₀ : Mem ℕ}
    {a : Mem ℕ} {h₁ : Mem F} {u₁ : Addr} {symbols : Mem Bool}

open Lobby Glass
variable {j₁ : Fin n → Fin n}

open Intake
variable {buf : Buffer F} {M' : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {p₂ : ℕ} {a₁ : Layout p₂ (∅ : Selection 0) n} {U₂ : Grid F}
    {q₁ : Fin n → ℤ}


namespace Express
universe ug
variable {ex : NR15.Exception.Solver.{ug} F} {Q₁ Q₂ : ℕ}

open NR15.Height NR15.Tier.Track NR15.Root.Tidy
variable {ι₀ : ℕ → ℕ}

open NR15.Laurel
variable {χ₁ : Fin n → Bool}

open NR15.Flag.RT
variable {r : Bool} {chk chk₁ : Check F (Fin n)}
  {rel : Fin n → Fin n → Prop} {Δ : Set (Fin n)}



variable {L₁ : ℕ}

variable {ε : ℝ}


local notation "target" => after d T z₀ V₀ W₀ D' p₀ u₁ h₁ a


set_option maxHeartbeats 1600000 in
theorem safe_rise (e : Rail.Grant task s d N H R b₁ t₀ T z₀ V₀ W₀ D' p₀ u₁ h₁ a c f root π q₁ Q A₀ O)
    (md : Lobby.Margin c z₀.old (2*T)) (sorted : Canopy.Sorted n z₀.old)
    (active : ∀ i, π i ≠ p i → i ∈ outside c)
    (past : ∀ i, π i ≠ p i → burden n N H b z₀.old (rowBits n d) c.hidden i ≤ T)
    (parity : ∀ i, p i % 2 = π i % 2) (bf : 4 ≤ b) :
    Light d N H b c (target) π p := by
  let τ : Account n := ⟨completed f task,e.base.sleep.stable,p⟩
  obtain ⟨j,Y,v⟩ := e.entered
  have u := received e v (τ:=τ) rfl parity md sorted
  obtain ⟨_,_,w⟩ := u.move.dock
  obtain ⟨r,δ,a₁,a₂⟩ := w.curve
  have h : Fallen n (arrived d z₀ V₀ D' p₀ u₁ h₁ a) T (target) δ :=
    ⟨⟨_,a₁⟩,a₂,u.first.valid,w.typed⟩
  have q (i : Fin n) (a : π i ≠ p i) :=
    illuminate u.origin.chart h w.names w.trees e.ok.tape e.ok.length
      (Glass.closed_labels e.ok.labels (fun _ m => e.base.sleep.same m)
        (fun _ m => e.base.sleep.same_fibre m))
      e.space.pairs e.ok.uniform e.ok.leaves e.base.sleep.stable (active i a) bf
      (by have := e.scale.wide;omega) (past i a)
  exact ⟨fun i a => (q i a).1,fun i a => (q i a).2.1,fun i a => (q i a).2.2⟩

theorem on_top
    (r : Light d N H b c z π p) (hear : Scanned κ π J rel Δ (outside c)) :
    Scanned κ π J rel Δ (chosen (currentPin n z) π p) := by
  have a : chosen (currentPin n z) π p ⊆ outside c := by
    rintro i ⟨j,m,v⟩
    have eq : i ∈ cluster z j := v.symm
    exact ⟨r.scope _ m eq,Set.disjoint_left.mp (r.away _ m) eq⟩
  exact fun k m z => hear k m (z.trans a)

theorem active_invoice {ν : Fin n → Prop}
    (e : Tidy.Invoice n κ ν L₁)
    (active : ∀ i, π i ≠ p i → ν i) :
    Tidy.Invoice n κ (fun i => π i ≠ p i) L₁ := by
  obtain ⟨z,m,q⟩ := e.amount
  exact ⟨z,fun i g => m i (active _ g),q⟩

end Express
end Pinnacle
end NR53.Repair.Actual.Middle.Veil
end
