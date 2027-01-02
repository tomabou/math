import NR15.Root.MdClipped
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Tidy
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Fold
open NR53.Phys.Reader.Collect NR53.Phys.Reader.Collect.Balance NR53.Front.Pile
open NR15.Root.Slice NR53.Branched.Reduce
local notation "pt" => NR53.Postorder.Split.cut
variable {o : ℕ}

open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested NR15.Root.Mid
variable {γ : Upper (Fin n)} {ρ : Fin n → Fin n} {χ : Fin n → Bool}

open NR53.Branched.Rescan.Period NR53.Branched.UpperFile
open NR53.Postorder.Split.Pages.LocalPath NR53.Wedge.Recover
open NR53.Wedge.Spin.Deferred.Nested.Cut

open NR53.Wedge.Spin.Deferred.Nested.Cut.Lens
open NR15.Root.Needles
variable {z : Lens F}
local notation "idx" => NR53.Wedge.Spin.Deferred.Nested.Cut.Lens.rank
variable {w : Set (Fin n) → Prop}

theorem pureTape (e : Upper.Kept (orderTag n κ).Known r₀ o γ ρ π P σ T E)
    (z : ∀ ⦃l β⦄, γ.Site l β → False) :
    γ.full.nodes = γ.nodes ∧
    Spin.Kept (orderTag n κ).Known r₀ o γ.full π P σ T E := by
  induction e with
  | real v => exact ⟨rfl,v⟩
  | @cut _ β _ _ _ _ l => exact (z (l:=l) (β:=β) ⟨rfl,rfl⟩).elim
  | merge _ _ d a b =>
    obtain ⟨u,f⟩ := a (fun _ _ h => z (.inl h))
    obtain ⟨v,g⟩ := b (fun _ _ h => z (.inr h))
    exact ⟨congrArg₂ Nat.add u v,.merge f (u.symm ▸ g) d⟩
  | raise _ a b c d e f g h i l y =>
    obtain ⟨u,v⟩ := y z
    exact ⟨congrArg (·+1) u,.raise v a b c d e f g h i (u.symm ▸ l)⟩
  | adjust _ t g y =>
    obtain ⟨u,v⟩ := y z
    exact ⟨u,.adjust v t (fun i w => ⟨(g i w).1,(g i w).2.1,(g i w).2.2.1⟩)⟩

def Matches (n : ℕ) (κ : Replace.Packet F) (m : Mem Bool) (w : Set (Fin n) → Prop) :=
  ∀ k < κ.1, m k = true ↔ ¬w (Old.area n κ k)

def Pruned (n : ℕ) (κ : Replace.Packet F) (m : Mem Bool)
    (o : ℕ) (γ : Upper (Fin n)) (π σ : Fin n → ℤ) (r : Bool) :=
  ∃ α : Spin.Structure (Fin n), ∃ p Q E, α.zone ⊆ γ.zone ∧
    idx m (o+γ.nodes) = idx m o + α.nodes ∧
    Spin.Kept (orderTag n (clip n κ m)).Known r (idx m o) α π p σ Q E

theorem keepAll (h : Matches n κ m w) (y : Upward w)
    (e : Upper.Kept (orderTag n κ).Known r₀ o γ ρ π P σ T E)
    (a : Deep w γ) (g : ¬w γ.zone) (l : o+γ.nodes ≤ κ.1) :
    Pruned n κ m o γ π σ r₀ := by
  have t (k : ℕ) (u : k < γ.nodes) : m (o+k) = true := by
    apply (h _ (by omega)).mpr
    exact fun b => g (y (fun i v => e.taped.span.inside (o+k) (by omega) (by omega) i v) b)
  have r (k : ℕ) (u : k ≤ γ.nodes) : idx m (o+k) = idx m o + k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← Nat.add_assoc,rank_yes _ _ (t k u),ih (Nat.le_of_succ_le u),Nat.add_assoc]
  obtain ⟨d,e₀⟩ := pureTape e (fun _ _ v => g (a.out y v))
  refine ⟨_,_,_,_,Set.Subset.refl γ.zone,?_,relocate e₀ ?_⟩
  · exact (r _ le_rfl).trans (congrArg (idx m o + ·) d.symm)
  rw [d]
  intro k u L π' p' s' l' j v G _ _ q
  rw [← r k u.le]
  exact trim_copy (z:=(((n,(0,0),0,fun _ => false),κ,m) : Lens F)) (n:=n) (i:=o+k)
    (show o+k < κ.1 by omega) (t _ u) q

theorem pruned (h : Matches n κ m w) (y : Upward w)
    (e : Upper.Kept (orderTag n κ).Known r₀ o γ ρ π P σ T E)
    (a : Deep w γ) (ri : Ripe γ) (odd : ∀ i, σ i % 2 = 1) (l : o+γ.nodes ≤ κ.1) :
    Pruned n κ m o γ π σ r₀ := by
  induction e with
  | real _ =>
    refine ⟨.void,_,_,_,fun _ x => x.elim,?_,.void (p:=fun _ => 0)⟩
    rw [Upper.nodes,Spin.Structure.nodes,show _ = 0 from ri,Nat.add_zero,Nat.add_zero]
  | cut =>
    exact ⟨.void,fun _ => 0,_,_,fun _ x => x.elim,rfl,.void⟩
  | @merge o α β _ π p σ _ _ _ _ _ _ d f g =>
    rw [Upper.nodes,← Nat.add_assoc] at l
    obtain ⟨α₁,q,Q,U,b,u,x⟩ := f (fun _ _ s => a (.inl s)) ri.1 odd (by omega)
    obtain ⟨β₁,t,T,V,c,v,z⟩ := g (fun _ _ s => a (.inr s)) ri.2 odd l
    have j := Disjoint.mono b c d
    let p' := fun i => if i ∈ α₁.zone then q i else t i
    have x' : Spin.Kept (orderTag n (clip n κ m)).Known r₀ (idx m o) α₁ π p' σ Q U :=
      .adjust x odd (fun i s => ⟨rfl,(ite_eq_left s).symm,rfl⟩)
    rw [u] at z
    have z' : Spin.Kept (orderTag n (clip n κ m)).Known r₀ (idx m o+α₁.nodes) β₁ π p' σ T V :=
      .adjust z odd (fun i s => ⟨rfl,(ite_eq_right (Set.disjoint_right.mp j s)).symm,rfl⟩)
    refine ⟨.merge α₁ β₁,_,_,_,Set.union_subset_union b c,?_,.merge x' z' j⟩
    rw [Upper.nodes,Spin.Structure.nodes,← Nat.add_assoc,v,u,Nat.add_assoc]
  | @raise o γ ρ π P σ T E b j v pin A e p f q g z c t r v₀ entry ih =>
    by_cases s : w γ.zone
    · rw [Upper.nodes,← Nat.add_assoc] at l
      have d : m (o+γ.nodes) ≠ true :=
        fun u => ((h _ l).mp u) ((Old.known_area entry).symm ▸ s)
      obtain ⟨α,q,Q,U,w,r,x⟩ := ih a ri odd (by omega)
      refine ⟨α,_,_,_,w,?_,x⟩
      rw [Upper.nodes,← Nat.add_assoc,rank_no _ _ d,r]
    exact keepAll h y (.raise e p f q g z c t r v₀ entry) a s l
  | adjust _ prev g a₀ =>
    obtain ⟨α,q,Q,U,u,r,x⟩ := a₀ a ri prev l
    exact ⟨α,q,Q,U,u,r,.adjust x prev (fun i s => ⟨(g i (u s)).1,rfl,(g i (u s)).2.2.1⟩)⟩

end NR15.Root.Tidy
