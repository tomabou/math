import NR15.Root.MdScale
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Scale
open NR15.Spur
open NR53 NR53.Repair Matrix Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l b t r a d u v N H M Q W : ℕ}
  {i j : Fin n} {Y : Type} {κ : Replace.Packet F} {m : Mem Bool} {μ : Fin n → Prop}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ} {α : ι → Y}
  {f : ι → Replace.Packet F} {g : ι → Mem Bool} {y : ι → Schedule}
  {n₀ d₀ a₀ b₀ h₀ M₀ N₀ Q₀ k₀ q₀ t₀ : ι → ℕ} {m₀ : ι → Bool}
  {w : ι → Mem ℤ} {X : ι → Grid F} {s : ι → Ids}


def Room (δ : ℝ) (u : Batch F) (N p : ℕ) (S : ℝ) :=
  Shear.area u.1.2.1.2 u.1.1.2.1 ≤ S ∧
  Shear.shortPrice δ (Compact.count (dirs u)) u.1.2.2.1 u.1.1.2.1 (width (Compact.count (dirs u)) u.1.2.2.1 u.1.1.2.1)
    (max (Compact.count (dirs u)) u.1.2.2.1) 4 p ≤ S ∧
  Certified u.1.1.1.1 u.1.1.1.2 u.1.1.2 u.1.2.1.1 u.1.2.1.2 u.1.2.2.1 u.1.2.2.2 N p u.2.1 u.2.2

theorem pay_active (d : 0 < δ) (a : ι → Batch F) (q : Budget S)
    (v : ∀ i, hits (a i)) (r : ∀ i, Room δ (a i) (N₀ i) (Q₀ i) (S i)) :
    Paid F a (fun i => runAt (a i)) S := by
  have j := pay_frame a q (fun i => (r i).1)
  have w := paid_output (fun i => (dirs (a i),make (a i))) d N₀ Q₀
    (fun i => (r i).2.2.closed) (fun i => (r i).2.2.fits)
    (S:=S) (fun i => (r i).1) (fun i => (r i).2.1)
  refine (j.seq w).congr ?_
  intro i
  have o := v i
  unfold Spur.hits at o
  rw [runAt,groupStep,ite_eq_left o]
  rfl

set_option maxHeartbeats 800000 in
theorem pay_step (d : 0 < δ) (a : ι → Batch F) (q : Budget S)
    (r : ∀ i, hits (a i) → Room δ (a i) (N₀ i) (Q₀ i) (S i)) :
    Paid F a (fun i => runAt (a i)) S := by
  have z : Fixed F (@hits F) := by wireStep
  apply Paid.split q (z.paid a q)
  · let L := {i : ι // hits (a i)}
    exact pay_active (ι:=L) (S:=fun i => S i.val) (N₀:=fun j => N₀ j.val)
      (Q₀:=fun j => Q₀ j.val) d (fun j => a j.val) (fun j => q j.val)
      (fun j => j.property) (fun j => r j.val j.property)
  let L := {i : ι // ¬hits (a i)}
  have u := Paid.input (F:=F) (a:=fun j : L => a j.val) (T:=fun j => S j.val)
  refine u.snd.snd.congr ?_
  intro j
  have o := j.property
  unfold Spur.hits at o
  rw [runAt,groupStep,ite_eq_right o]


section
variable {c p : ℕ}
theorem total_le (g : M ≤ H) (h : 0 < H) (a₀ : a ≤ N) (b₀ : b ≤ N)
    (r₀ : a*b ≤ N*(H*H)) (e : k ≤ H*H) (l : c ≤ H*H) (l₁ : c ≤ N)
    (x : u ≤ a+c) (d : M*p ≤ H*Q) :
    64*(N*(k+c+M*p)+u*(M+logFactor N+b+1)) ≤ sheet N H Q := by
  have w₁ : k+c+M*p ≤ 2*(H*H+H*Q) := by
    omega
  have q₀ : M+logFactor N+b+1 ≤ 4*(H*H)*(logFactor N+1)+b := by
    have := Nat.le_mul_of_pos_left (logFactor N+1) (Nat.mul_pos h h)
    have t := Nat.le_mul_of_pos_right (H*H) (show 0 < logFactor N + 1 by omega)
    have z := Nat.le_mul_of_pos_left H h
    rw [Nat.mul_assoc 4]
    omega
  have v₃ : c*b ≤ H*H*N := Nat.mul_le_mul l b₀
  have q₁ := Nat.mul_le_mul_left u q₀
  have q₂ := Nat.mul_le_mul_right b x
  have q₃ : u ≤ 2*N := by omega
  have q₄ := Nat.mul_le_mul_right (4*(H*H)*(logFactor N+1)) q₃
  have q₅ := Nat.mul_le_mul_left N w₁
  unfold sheet
  nlinarith only [q₁,q₂,q₄,q₅,r₀,v₃,Nat.zero_le (N*H*H),Nat.zero_le (N*H*Q),
    Nat.zero_le (N*H*H*logFactor N),Nat.zero_le (N*H*Q*logFactor N)]


end

def GoodRows (n a b N H M : ℕ) (κ : Replace.Packet F) (y : Schedule) :=
  ∀ q t, 0 < (selected κ y q t).1 →
    Short N H M (Compact.count (directory κ a t)) b (selected κ y q t).1

structure Plan (n d N H M Q : ℕ) [NeZero n] (κ : Replace.Packet F)
    (μ : Fin n → Prop) (m : Mem Bool) : Prop where
  enough : M ≤ H
  score : ∃ W, M*W ≤ H*Q ∧ Engine n d N H W κ μ m
  white : GoodRows n n d N H M κ (plan n κ m)
  black : GoodRows n d n N H M κ (plan n κ m)

def Prepared (n a b N H M Q : ℕ) (κ : Replace.Packet F) (y : Schedule) :=
  ∃ (_inst : NeZero n) (d : ℕ) (μ : Fin n → Prop) (m : Mem Bool) (W : ℕ),
    M ≤ H ∧ M*W ≤ H*Q ∧ Engine n d N H W κ μ m ∧
      Labels n κ μ y ∧ Profile n d a b ∧ GoodRows n a b N H M κ y

namespace Prepared
variable {u₁ : Schedule} (p : Prepared n a b N H M Q κ u₁)
include p
theorem collected (q : ℕ) :
    ∑ t ∈ range κ.1, unitFee n a b N M κ u₁ q t ≤ sheet N H Q := by
  obtain ⟨i,d,μ,m,W,ml,lim,h,z,v₀,_⟩ := p
  letI : NeZero n := i
  let C := carriers κ u₁ q
  let k := fun t => (selected κ u₁ q t).1
  let l := fun t => Compact.count (directory κ a t)
  let p := debt n κ u₁ q
  let f := M+logFactor N+b+1
  have c := total_le ml h.positive (v₀.rows.trans h.cols) (v₀.cols.trans h.cols)
    (h.desk v₀) ((z.totals q).trans h.tall) h.tall h.count
    (h.volume z v₀.rows q) ((Nat.mul_le_mul_left M (h.surcharges z q)).trans lim)
  apply le_trans (le_of_eq _) c
  unfold unitFee
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← sum_filter]
  change κ.1*(64*N) + ∑ t ∈ C, 64*(N*(k t+M*p t)+l t*f) =
    64*(N*((∑ t ∈ C, k t)+κ.1+M*∑ t ∈ C, p t)+(∑ t ∈ C, l t)*f)
  rw [← Finset.mul_sum,sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
    sum_add_distrib,← Finset.mul_sum]
  ring

theorem bill {q : ℕ} (e : Bool) (δ : ℝ) :
    ∑ j ∈ range κ.1, adjust δ H (unitFee n a b N M κ u₁ q (Height.pos e κ.1 j)) ≤
      adjust δ H (sheet N H Q) := by
  have w := (rotate e (unitFee n a b N M κ u₁ q) κ.1).trans_le (p.collected q)
  have r := adjust_mono w δ H
  simpa only [adjust,Nat.cast_sum,Finset.mul_sum] using r

theorem room {q t : ℕ} {e : Bool} {Z : Grid F}
    (d₀ : 0 ≤ δ) (a₁ : 0 < a)
    (h₁ : hits (task κ u₁ (times κ u₁) H a b e q t Z)) :
    Room δ (task κ u₁ (times κ u₁) H a b e q t Z) N (debt n κ u₁ q t)
      (adjust δ H (unitFee n a b N M κ u₁ q t)) := by
  obtain ⟨i,d,μ,m,W,ml,lim,h,z,j,g⟩ := p
  letI : NeZero n := i
  have v : 0 < (selected κ u₁ q t).1 := of_decide_eq_true h₁
  have r := h.within z v
  have s := (z.length_eq (q:=q) (t:=t)).trans_le
    ((card_filter_le ..).trans_eq (card_range _))
  have b₁ := j.rows.trans h.cols
  have a₂ := Compact.built (cover κ a t) a
  rw [charge_eq v]
  refine ⟨?_,?_,h.certify (e:=e) (X:=Z) z j a₁ v⟩
  · exact (Nat.cast_le.mpr (stamp_le h.wide b₁ _ _ _ _ _)).trans (grow d₀ h.positive _)
  have e := h.certify (e:=e) (X:=Z) z j a₁ v
  have z₁ := e.closed.fits e.fits
  exact (g q t v).cost h.wide (a₂.bound.trans b₁) (j.cols.trans h.cols)
    (s.trans h.count) z₁.width d₀ _ (by
      let f := selected κ u₁ q t
      let x := Height.slots f.2 f.1
      have w := (Height.bounds (NR53.Branched.orderTag n κ) x (times κ u₁)
        (Height.choice (NR53.Branched.orderTag n κ) x (times κ u₁))).2
      have a : x.card ≤ f.1 := card_image_le.trans_eq (card_range _)
      unfold debt Height.surcharge
      dsimp only [x,f] at *
      omega)

theorem charge {q t : ℕ} (d₀ : 0 ≤ δ) :
    1 ≤ adjust δ H (unitFee n a b N M κ u₁ q t) ∧
    (κ.1:ℝ) ≤ adjust δ H (unitFee n a b N M κ u₁ q t) := by
  obtain ⟨i,d,μ,m,W,ml,lim,h,z,j,g⟩ := p
  letI : NeZero n := i
  have r := h.wide
  have u : N ≤ unitFee n a b N M κ u₁ q t := by unfold unitFee;omega
  exact ⟨(Nat.one_le_cast.mpr (r.trans_le u)).trans (grow d₀ h.positive _),
    (Nat.cast_le.mpr (h.count.trans u)).trans (grow d₀ h.positive _)⟩


theorem budget (d₀ : 0 ≤ δ) : Funding δ n N H Q := by
  obtain ⟨i,d,μ,m,W,ml,lim,h,z,j,g⟩ := p
  letI : NeZero n := i
  have v₀ := base_total_le d₀ h.wide h.positive Q
  exact ⟨h.cols,(one_base _).trans v₀,sheet_count h.wide h.positive d₀ Q,
    v₀,base_total d₀ h.wide h.positive Q⟩

theorem funds (d₀ : 0 ≤ δ) : 1 ≤ adjust δ H (sheet N H Q) :=
  (p.budget d₀).strip

end Prepared

end NR15.Root.Scale
