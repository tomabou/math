import NR15.Flag.GlassOpen

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Glass
open NR53 NR15.Run Finset
variable {F : Type} [Field F] [DecidableEq F]
    {a b c i j k t m n w d : ℕ}
    {q : Mem ℤ} {x : Mem ℕ} {y : Mem F}
    {ι : Type*} {T U : ι → ℝ}

variable {κ : Replace.Packet F} {u : Ids}

open NR53.Skew NR53.Branched NR53.Branched.Refill
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open NR53.Wedge.Spin.Deferred.Nested
open scoped Classical
variable {r ρ φ : Fin n → Fin n}
    {π τ s : Fin n → ℤ} {Q : FamilyOut F (Fin n)}
    {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {A : Wedge.Form F (Fin n → F)} {L : Set (Fin n)}
    {α : Spin.Structure (Fin n)} {c : Upper (Fin n)}
    {z : Glass.Form F} {l : ℤ} {w : Fin n → Bool}
    {a₀ b₀ : Fin n} {h₀ : Bool}

open NR53.Branched.Rescan.Period NR53.Branched.Rescan.Period.Bound
open NR53.Branched.Restart NR53.Phys
variable {p d₀ : ℕ} {S S₀ : Selection d₀} {e : Reprice.Task (Ordinary.Name p S₀) n}
    {u₀ : ℕ → Set (Fin n) → Wedge.Form F (Fin n → F) → Prop}

open NR15.Root
variable {D : Postorder.Split.Table} {p₀ : Mem ℕ} {X : Desk F} {z₀ : Mid.Shelf F}
    {a : Mem ℕ} {V U₀ : Grid F} {b : Addr} {m₀ : Mem F}

open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle NR15.Reel NR15.Filtered Matrix
variable [NeZero n] {K : Matrix (Fin n) (Fin n) F}

open NR53.Front NR53.Branched.Rescan
variable {f : Fin n → Fin n} {G : Fin n → FamilyOut F (Fin n)}

def depth (κ : Replace.Packet F) (i k : ℕ) :=
  ((range k).filter (fun j => has κ i j = true)).card

theorem depth_succ (κ : Replace.Packet F) (i k : ℕ) :
    depth κ i (k+1) = depth κ i k + if has κ i k then 1 else 0 := by
  unfold depth
  rw [range_add_one,filter_insert]
  split
  · exact card_insert_of_notMem (fun h => (Nat.lt_irrefl k) (mem_range.mp (mem_filter.mp h).1))
  rw [add_zero]

theorem depth_mono (κ : Replace.Packet F) (i : ℕ) (b : j ≤ k) :
    depth κ i j ≤ depth κ i k :=
  card_le_card (filter_subset_filter _ (range_mono b))

theorem depth_lt (g : has κ i j = true) (b : j < k) :
    depth κ i j < depth κ i k := by
  have h := depth_mono κ i b
  rwa [depth_succ,ite_eq_left g] at h

def heightAt (p : Pile F) (a : ℕ) := if a = p.2.1 then p.1 else (p.2.2 a).1

structure Slots (κ : Replace.Packet F) (i : ℕ) (p : Pile F) (pin root : ℕ) : Prop where
  size : p.2.1 = depth κ i κ.1
  base : savedName p pin 0 = root
  empty : heightAt p 0 = 0
  top : ∀ k < κ.1, has κ i k = true →
    savedName p pin (depth κ i k + 1) = (κ.2.1.2 k).1
  length : ∀ k < κ.1, has κ i k = true →
    heightAt p (depth κ i k + 1) = (κ.2.1.2 k).2.2.2.1.toNat
  delta : ∀ k < κ.1, has κ i k = true →
    (p.2.2 (depth κ i k)).2.2.1 = κ.2.2 k i - if decide (i = (κ.2.1.2 k).1) then 1 else 0

namespace Slots

theorem find (h : i < depth κ k j) :
    ∃ o < j, has κ k o = true ∧ depth κ k o = i := by
  induction j with
  | zero => simp [depth] at h
  | succ j ih =>
    by_cases t : i < depth κ k j
    · obtain ⟨o,b,u,r⟩ := ih t
      exact ⟨o,b.trans (Nat.lt_succ_self _),u,r⟩
    rw [depth_succ] at h
    split at h
    · next e => exact ⟨j,Nat.lt_succ_self _,e,by omega⟩
    omega

variable {y : Refill.File F}
theorem step : (y.cell i k).2.2.2.1 = depth y.tape i k := by
  induction k with
  | zero => simp [depth,File.cell,File.seed,scan,blankPile]
  | succ k ih =>
    rw [depth_succ]
    change (y.write i k (y.cell i k)).2.2.2.1 =
      _ + if (y.flags k).2.2.2.2 i then 1 else 0
    simp only [File.write]
    split
    · exact congrArg (· + 1) ih
    exact ih

theorem tip_of_add (p : Pile F) (k a j b i : ℕ) (v : F) (z : Front.Data F) (r : k ≤ p.2.1) :
    savedName (p.add a j v z i) b k = savedName p j k ∧
      heightAt (p.add a j v z i) k = heightAt p k := by
  simp only [Pile.add,savedName,heightAt]
  by_cases t : k = p.2.1
  · subst k; simp
  simp [t,store_other _ _ t,Nat.ne_of_lt (Nat.lt_succ_of_le r)]

theorem preserved (h : j ≤ k) (r : t ≤ depth y.tape i j) :
    savedName (y.cell i k).2.2 (y.cell i k).1 t = savedName (y.cell i j).2.2 (y.cell i j).1 t ∧
    heightAt (y.cell i k).2.2 t = heightAt (y.cell i j).2.2 t := by
  induction k,h using Nat.le_induction with
  | base => exact ⟨rfl,rfl⟩
  | succ k h ih =>
    have b : t ≤ (y.cell i k).2.2.2.1 := by rw [step]; exact r.trans (depth_mono _ _ h)
    simp only [File.cell,scan] at ⊢
    rw [File.write]
    split
    · exact ⟨(tip_of_add _ _ _ _ _ _ _ _ b).1.trans ih.1,(tip_of_add _ _ _ _ (y.flags k).1 _ _ _ b).2.trans ih.2⟩
    exact ih

theorem offset (h : j ≤ k) (r : t < depth y.tape i j) :
    (y.cell i k).2.2.2.2 t = (y.cell i j).2.2.2.2 t := by
  induction k,h using Nat.le_induction with
  | base => rfl
  | succ k h ih =>
    have b : t < (y.cell i k).2.2.2.1 := by rw [step];exact r.trans_le (depth_mono _ _ h)
    change (y.write i k (y.cell i k)).2.2.2.2 t = _
    rw [File.write]
    split
    · exact (store_other _ _ b.ne).trans ih
    exact ih

theorem record (b : k < y.count) (h : has y.tape i k = true) :
    savedName (y.cell i y.count).2.2 (y.cell i y.count).1 (depth y.tape i k + 1) = (y.flags k).1 ∧
    heightAt (y.cell i y.count).2.2 (depth y.tape i k + 1) = (y.flags k).2.2.2.1.toNat ∧
    ((y.cell i y.count).2.2.2.2 (depth y.tape i k)).2.2.1 = Fast.delta y k i := by
  have u : depth y.tape i k + 1 = depth y.tape i (k+1) := by rw [depth_succ,ite_eq_left h]
  have v : (y.flags k).2.2.2.2 i = true := h
  have r : depth y.tape i k < depth y.tape i (k+1) := u.le
  obtain ⟨x,l⟩ := preserved b u.le
  rw [x,l,offset b r,← step]
  change savedName (y.write i k (y.cell i k)).2.2 (y.write i k (y.cell i k)).1 _ = _ ∧
    heightAt (y.write i k (y.cell i k)).2.2 _ = _ ∧
    ((y.write i k (y.cell i k)).2.2.2.2 _).2.2.1 = _
  simp only [File.write,v,ite_true,savedName,heightAt,Pile.add,store_same]
  exact ⟨trivial,trivial,rfl⟩

theorem book (y : Refill.File F) (i : ℕ) :
    Slots y.tape i (y.cell i y.count).2.2 (y.cell i y.count).1 (y.root i) := by
  refine ⟨step,position _ _ _,?_,fun k b h => (record (y:=y) b h).1,
    fun k b h => (record (y:=y) b h).2.1,fun k b h => (record (y:=y) b h).2.2⟩
  exact (preserved (y:=y) (i:=i) (Nat.zero_le y.count) (Nat.zero_le _)).2

end Slots

theorem Open.slots {U : Grid F} (v : Open X U e c r π τ Q A₀ A K f G) (i : Fin n) :
    Slots X.pack.tape i.val (piles n X.start i) (f i).val (r i).val := by
  rw [Deck.tower v.live,← v.live.head,File.heads,tab_in _ _ (i.isLt.trans_eq v.live.size.symm),
    v.live.line,← v.live.label]
  exact Slots.book X.file i.val

end NR15.Flag.Glass
