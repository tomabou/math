import NR15.Tier.SqPermit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil

open Matrix Finset Skew Skew.Hubs Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Phys.Reader.Collect.ByOwner Branched Branched.Refill
open Ordinary Phase NR53.Repair.Actual.Forest
open Postorder Postorder.Split Contacts.Remap Observed
open Substitute.Pool Phys.Uncut Phys.Uncut.Timeline.Track
open NR15 NR15.Radius
variable {F : Type} [Field F] [DecidableEq F] {r h n m l o j d W : ℕ}
  {T : Selection r}
  {C K G D : Matrix (Fin n) (Fin n) F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)} {g : Fin n → Fin n}
  {z : Cabinet F} {x y : Tableau F} {κ κ' : Replace.Packet F}
  {O : Form F (Fin n → F)}
  {α β γ : Spin.Structure (Fin n)} {π P Q : Fin n → ℤ}
  {side : Fin n → Bool} {Y : FamilyOut F (Fin n)}
  {A A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {heads labels : Mem ℕ} {i k : Fin n}
variable [NeZero n] {solver : Sparse.Input F → Sparse.Stage F}
  {issuer : Issuer F} {op : Sparse.Diagonal F}

open NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
open NR15.Reel NR15.Log NR15.Shoal
open NR53.Phys.Reader.Collect.Balance

variable {ι : Type*} {δ : ℝ}
  {a₀ b₀ h₀ n₀ t₀ k₀ W₀ : ι → ℕ}
  {T₀ : ι → ℝ}

variable {root f : Fin n → Fin n} {σ π₀ : Fin n → ℤ} {X : Set (Fin n)}
  {mates : Mem ℕ} {b c : Bool}

variable {p₀ : Fin n → ℤ} {L : Set (Fin n)}
  {h₁ : Fin n → Pile F} {μ : Mem Bool}

variable {J : Matrix (Fin n) (Fin n) F} {fees inc : Mem ℤ}

variable {file : Refill.File F} {pin : Fin n → Fin n}
  {G₀ : Fin n → FamilyOut F (Fin n)} {R : ℕ} {Z : Grid F} {out : Rescan.Renew.Raise.Done F}

variable {J₀ : Matrix (Fin n) (Fin n) F}
open Branched.Rescan.Renew

variable {D₀ D₁ : Matrix (Fin n) (Fin n) F} {Y₀ Y₁ : FamilyOut F (Fin n)} {W' : (Fin n → F) →ₗ[F] (Fin n → F)}


open Branched.Rescan.Period
variable {z' : Cabinet F}


variable {K' : Matrix (Fin n) (Fin n) F}

variable {b' : ℕ} {book : Layout b' T n} {τ : Account n}

variable {w : Review.Data F}

variable {ν : Fin n → Prop} {V₁ V₂ : Matrix (Fin n) (Fin n) F}

open Branched.Reduce Branched.Reduce.Peel Branched.Restitch Phys.Bands
variable {I : Type} [Fintype I] {ν₀ : Reprice.Task I n}


variable {lit : Mem Bool}

theorem noncombine (a : Economy n lit κ) {i j : ℕ} (h : i < j) (r : j < κ.1) :
    Reduce.test n (fetch κ j) (fetch κ i) ≠ true := by
  intro e
  have u : (fetch κ j).1.1 = (fetch κ i).1.1 ∧
      ∀ k : Fin n, (fetch κ j).1.2.2.2.2 k.val = (fetch κ i).1.2.2.2.2 k.val := by
    simpa [Reduce.test,masks_ok] using e
  refine a.distinct _ _ h r ?_ (congrArg lit u.1.symm)
  ext k
  simp only [Peel.zone,Set.mem_ofPred_eq,u.2 k]

def Intact (n : ℕ) (κ : Replace.Packet F) :=
  κ.2.1.1 = n ∧ ∀ i ≥ κ.1, Reduce.fetch κ i = fetch (Reduce.base F n) i

theorem intact_extract {l : Roll.Layer F} (g : Collect.Rapid.Good n l) :
    Intact n (Collect.extract l) := by
  have q (x : Roll.Layer F) {e : ℕ} (h : Roll.depth x < e) (y : Replace.Packet F)
      (a : Intact n y) (g : Collect.Rapid.Good n x) : Intact n (Collect.walk e x y).1 := by
    induction e generalizing x y with
    | zero => omega
    | succ e ih =>
      cases t : Roll.pending x
      · rw [Collect.done t];exact a
      obtain ⟨b,c,k,m,_⟩ := g.opened t
      have d := ih _ (by omega) y a b
      rw [Collect.step t]
      refine ih _ (by omega) _ ⟨d.1,?_⟩ c
      intro i hi
      let z := (Collect.walk e (Collect.kids x) y).1
      change z.1+1 ≤ i at hi
      have r : i ≠ z.1 := by omega
      exact (show fetch (Collect.push x z) i = fetch z i by
        simp only [fetch,Collect.push,Collect.addLine,store_other _ _ r]).trans
          (d.2 _ (Nat.le_of_succ_le hi))
  exact q l (Nat.lt_succ_self _) (Collect.start l) ⟨g.size,fun _ _ => rfl⟩ g

theorem pack_unchanged (a : Economy n lit κ) (b : Intact n κ) : Reduce.pack n κ = κ := by
  have g (k : ℕ) (e : k ≤ κ.1) :
      (scanTo n κ k).1 = k ∧ Intact n (scanTo n κ k) ∧
      ∀ j < k, fetch (scanTo n κ k) j = fetch κ j := by
    induction k with
    | zero => exact ⟨rfl,⟨rfl,fun _ _ => rfl⟩,fun _ v => (Nat.not_lt_zero _ v).elim⟩
    | succ k ih =>
      obtain ⟨t,u,f⟩ := ih (Nat.le_of_succ_le e)
      let y := scanTo n κ k
      have h : scanTo n κ (k+1) = Reduce.put n y k (fetch κ k) := by
        change Reduce.update n (fetch κ k) (scanTo n κ k) = _
        rw [Reduce.update,t]
        split
        · rename_i r
          have l := Nat.sub_lt (of_decide_eq_true r) (Nat.zero_lt_one)
          rw [f _ l,ite_eq_right (noncombine a l e)]
        rfl
      rw [h]
      refine ⟨rfl,⟨rfl,?_⟩,?_⟩
      · intro i b
        change k+1 ≤ i at b
        have l : i ≠ k := by omega
        exact (show fetch (Reduce.put n y k (fetch κ k)) i = fetch y i by
          simp only [fetch,Reduce.put,store_other _ _ l]).trans (u.2 _ (t.le.trans (Nat.le_of_succ_le b)))
      intro j l
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|r
      · simp [fetch,Reduce.put]
      exact (show fetch (Reduce.put n y k (fetch κ k)) j = fetch y j by
        simp only [fetch,Reduce.put,store_other _ _ r.ne]).trans (f _ r)
  obtain ⟨r,t,f⟩ := g κ.1 le_rfl
  have l (i : ℕ) : fetch (Reduce.pack n κ) i = fetch κ i := by
    by_cases m : i < κ.1
    · exact f i m
    exact (t.2 _ (r.le.trans (le_of_not_gt m))).trans (b.2 _ (le_of_not_gt m)).symm
  exact Prod.ext r (Prod.ext (Prod.ext (t.1.trans b.1.symm)
    (funext fun i => congrArg Prod.fst (l i))) (funext fun i => congrArg Prod.snd (l i)))

end NR53.Repair.Actual.Middle.Veil
