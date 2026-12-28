import GMP.Epoch.Serve
import GMP.Tiered.Setup
import GMP.NearCost.Balance

/-!
# Paying both near services with one common exponent

Activation work for all dates, including the possible last date
without a successful augmentation, is charged at installation.
-/

namespace GMP.Sunset

open GMP.Search GMP.Search.Ordered.Input GMP.Panels GMP.Panels.FrozenChart
open GMP.Tour.History (Data)
open GMP.Epoch
open GMP.Near.Engine (Batch)

variable {n m k c C e D A c₀ extra rate cap j : ℕ}
  {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {W : Type} {ask : Shelf.Get W}
  {F : Thick.Device W Data} {α : Duo (Space F)}
  {x y : Batch 4} {b : Place h F ask c cap}

attribute [local irreducible] Time.width NearCost.unit Capped.cap


noncomputable def capital (α : Duo (Space F)) (x y : Batch 4)
    (n m k cap c C e D A : ℕ) :=
  A*(m*Time.width n) + beginFee α x y +
    (cap+1)*(NearCost.daily F n k cap c C e D + refresh α x y + Duo.activationCost + 20) + 100

def degree (α : Duo (Space F)) := α.l.degree + α.r.degree

def charge (α : Duo (Space F)) (c₀ : ℕ) :=
  Near.Engine.coefficient c₀*α.l.A + Near.Engine.coefficient c₀*α.r.A

def find (α : Duo (Space F)) := 2*α.l.A + 2*α.r.A

variable (sh : Budget.Shape n m k) (lo : Time.scale n Time.cutoff < ((2*k+1 : ℕ) : ℝ))
    (left : Tiered.Built true h b.contact b.cluster b.point b.store cap c₀ extra x)
    (right : Tiered.Built false h b.contact b.cluster b.point b.store cap c₀ extra y)

include sh left right

theorem lookup (α : Duo (Space F)) :
    search α x y ≤ find α*NearCost.unit n k (degree α) := by
  rw [find,Nat.add_mul]
  exact Nat.add_le_add
    (NearCost.fee sh x left.n_eq left.level α.l.A (Nat.le_add_right ..))
    (NearCost.fee sh y right.n_eq right.level α.r.A (Nat.le_add_left ..))

include lo

theorem dates (eq : cap = Capped.cap n k) (hc : 100 ≤ c₀)
    (hl : 0 < α.l.A) (hr : 0 < α.r.A) :
    beginFee α x y + (cap+1)*(refresh α x y+2) ≤
      charge α c₀*(m*NearCost.unit n k (degree α)) := by
  rw [α.expenses,eq,charge,Nat.add_mul]
  exact Nat.add_le_add
    (NearCost.expense sh lo x left.n_eq left.level left.size (by omega) hl (Nat.le_add_right ..))
    (NearCost.expense sh lo y right.n_eq right.level right.size (by omega) hr (Nat.le_add_left ..))

end GMP.Sunset

/-! # Per-entry and per-probe prices in the near range -/

namespace GMP.Sunset

open GMP.Search GMP.Search.Ordered.Input GMP.Panels GMP.Panels.FrozenChart
open GMP.Tour.History (Data)
open GMP.Epoch
open GMP.Near.Engine (Batch)

variable {n m k c C e D A c₀ extra rate cap j : ℕ}
  {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {W : Type} {ask : Shelf.Get W}
  {F : Thick.Device W Data} {α : Duo (Space F)}
  {x y : Batch 4} {b : Place h F ask c cap}

attribute [local irreducible] Time.width NearCost.unit Capped.cap


noncomputable def single :=
  Direct.lowerCode.bounded.choose + EntryList.single_spec.choose*12 + 1

noncomputable def entry (d₀ a₀ : ℕ) := 3*(d₀*11+single+Console.extra)+a₀+14

noncomputable def probe (α : Duo (Space F)) (rate : ℕ) :=
  Direct.Machine.price 0 0 + 2*single + (find α + (overhead 0 + rate*12))

theorem affine (x y : ℕ) :
    Direct.Machine.price x y = Direct.Machine.price 0 0 + 2*x+y := by
  unfold Direct.Machine.price Direct.reporting Direct.cost
  omega

theorem raised (x : ℕ) : overhead x = overhead 0 + x := by
  unfold overhead
  omega

variable (sh : Budget.Shape n m k) (lo : Time.scale n Time.cutoff < ((2*k+1 : ℕ) : ℝ))

include sh

theorem positive : 0 < NearCost.unit n k j :=
  (Time.width_pos sh.vertices).trans_le (NearCost.width n k j)

theorem batch_width : batchWidth n m ≤ 11*NearCost.unit n k j := by
  have v := sh.depth
  have w := NearCost.width n k j
  have p := positive (j := j) sh
  unfold batchWidth
  omega

include lo

theorem atlas (eq : cap = Capped.cap n k) :
    Near.Atlas.fee cap ≤ 12*NearCost.unit n k j := by
  rw [Near.Atlas.fee,eq,Nat.add_comm]
  exact (NearCost.cap_width sh lo).trans (Nat.mul_le_mul_left _ (NearCost.width n k j))

theorem scalar (eq : cap = Capped.cap n k) :
    Direct.singleCost cap ≤ single*NearCost.unit n k j := by
  have p := positive (j := j) sh
  rw [Direct.singleCost,single,Nat.add_mul,Nat.add_mul,Nat.mul_assoc,Nat.one_mul]
  exact Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_right _ p)
    (Nat.mul_le_mul_left _ (atlas sh lo eq))) p

theorem read (eq : cap = Capped.cap n k) (d₀ a₀ : ℕ) :
    let d := d₀*batchWidth n m + Direct.singleCost cap + Console.extra
    3*d+a₀+14 ≤ entry d₀ a₀*NearCost.unit n k j := by
  have p := positive (j := j) sh
  simp only [entry,Nat.add_mul,Nat.mul_assoc]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left _ (batch_width sh)) (scalar sh lo eq))
    (Nat.le_mul_of_pos_right _ p))) (Nat.le_mul_of_pos_right _ p)) (Nat.le_mul_of_pos_right _ p)

theorem consult (eq : cap = Capped.cap n k) (rate : ℕ)
    (hs : search α x y ≤ find α*NearCost.unit n k j) :
    Epoch.price α x y rate cap ≤ probe α rate*NearCost.unit n k j := by
  have p := positive (j := j) sh
  rw [Epoch.price,affine,Epoch.fee,raised]
  simp only [probe,Nat.add_mul,Nat.mul_assoc]
  exact Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_right _ p)
    (Nat.mul_le_mul_left _ (scalar sh lo eq))) (Nat.add_le_add hs
      (Nat.add_le_add (Nat.le_mul_of_pos_right _ p) (Nat.mul_le_mul_left _ (atlas sh lo eq))))

end GMP.Sunset

/-! # Estimate for the installation budget, including unused daily capacity -/

namespace GMP.Sunset

open GMP.Search GMP.Search.Ordered.Input GMP.Panels GMP.Panels.FrozenChart
open GMP.Tour.History (Data)
open GMP.Epoch
open GMP.Near.Engine (Batch)

variable {n m k c C e D A c₀ extra rate cap j : ℕ}
  {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {W : Type} {ask : Shelf.Get W}
  {F : Thick.Device W Data} {α : Duo (Space F)}
  {x y : Batch 4} {b : Place h F ask c cap}

attribute [local irreducible] Time.width NearCost.unit Capped.cap


noncomputable def multiplier (α : Duo (Space F)) (c₀ A H : ℕ) :=
  A+charge α c₀+H+5*(Duo.activationCost+20)+100

private theorem budget {U w S J H a r t d f : ℕ}
    (pos : 0 < m) (up : 0 < U) (limit : t ≤ 5*m) (small : w ≤ U)
    (fees : t*d ≤ H*m) (opened : a+t*(r+2) ≤ J*(m*U)) :
    S*(m*w)+a+t*(d+r+f+20)+100 ≤ (S+J+H+5*(f+20)+100)*(m*U) := by
  have v := Nat.le_mul_of_pos_right m up
  have setup : S*(m*w) ≤ S*(m*U) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ small)
  have jobs := fees.trans (Nat.mul_le_mul_left H v)
  have endDay : t*(f+20) ≤ 5*(f+20)*(m*U) := by
    rw [Nat.mul_comm 5 (f+20),Nat.mul_assoc,Nat.mul_comm t]
    exact Nat.mul_le_mul_left _ (limit.trans (Nat.mul_le_mul_left _ v))
  have one := Nat.le_mul_of_pos_right 100 (pos.trans_le v)
  simp only [Nat.mul_add] at opened endDay
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.add_mul]
  simp only [Nat.mul_add]
  omega

theorem bound {H : ℕ} (sh : Budget.Shape n m k)
    (lo : Time.scale n Time.cutoff < ((2*k+1 : ℕ) : ℝ)) (eq : cap = Capped.cap n k)
    (left : Tiered.Built true h b.contact b.cluster b.point b.store cap c₀ extra x)
    (right : Tiered.Built false h b.contact b.cluster b.point b.store cap c₀ extra y)
    (hc : 100 ≤ c₀) (hl : 0 < α.l.A) (hr : 0 < α.r.A)
    (day : (cap+1)*NearCost.daily F n k cap c C e D ≤ H*m) :
    capital α x y n m k cap c C e D A ≤ multiplier α c₀ A H*(m*NearCost.unit n k (degree α)) := by
  have capBound : cap ≤ n := by
    rw [eq,NearCost.cap_eq sh lo]
    exact Nat.div_le_self ..
  have room : cap+1 ≤ 5*m := by have := sh.dense; have := sh.pairs; omega
  exact budget sh.pairs (positive sh) room (NearCost.width n k _) day
    (dates sh lo left right eq hc hl hr)

end GMP.Sunset

/-! # One uniform invoice for the whole numerical service -/

namespace GMP.Sunset

open GMP.Search GMP.Search.Ordered.Input GMP.Panels GMP.Panels.FrozenChart
open GMP.Tour.History (Data)
open GMP.Epoch
open GMP.Near.Engine (Batch)

variable {n m k c C e D A c₀ extra rate cap j : ℕ}
  {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {W : Type} {ask : Shelf.Get W}
  {F : Thick.Device W Data} {α : Duo (Space F)}
  {x y : Batch 4} {b : Place h F ask c cap}

attribute [local irreducible] Time.width NearCost.unit Capped.cap


theorem invoice (α : Duo (Space F)) (c C e D A c₀ extra rate d₀ a₀ : ℕ)
    (hc : 100 ≤ c₀) (hl : 0 < α.l.A) (hr : 0 < α.r.A) :
    ∃ (j : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ {n m k : ℕ} {G : Instance (Fin n) (Fin m)}
      {s : UMP.Selection m} {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
      {h : FrozenChart G s t k a} {ask : Shelf.Get W} {cap : ℕ} {x y : Batch 4} {p : ℕ}
      (b : Place h F ask c cap),
      Budget.Shape n m k → Time.scale n Time.cutoff < ((2*k+1 : ℕ) : ℝ) →
      cap = Capped.cap n k →
      Tiered.Built true h b.contact b.cluster b.point b.store cap c₀ extra x →
      Tiered.Built false h b.contact b.cluster b.point b.store cap c₀ extra y →
      p ≤ capital α x y n m k cap c C e D A →
      let d := d₀*batchWidth n m + Direct.singleCost cap + Console.extra
      let f := Epoch.price α x y rate cap
      Shelf.Invoice n m k j K p (3*d+a₀+14) 0 (7*f+80) f := by
  obtain ⟨H,days⟩ := NearCost.daily_bound F c C e D
  let v := multiplier α c₀ A H+entry d₀ a₀+probe α rate
  obtain ⟨K,pos,applyBill⟩ := NearCost.invoice v (degree α)
  refine ⟨degree α,K,pos,?_⟩
  intro n m k G s t a h ask cap x y p b sh lo eq left right paid
  have day : (cap+1)*NearCost.daily F n k cap c C e D ≤ H*m := by
    rw [eq]
    exact days sh lo
  have base := bound (A := A) sh lo eq left right hc hl hr day
  have hit := consult sh lo eq rate (lookup sh left right α)
  apply applyBill sh lo
  · exact (paid.trans base).trans (Nat.mul_le_mul_right _ (show multiplier α c₀ A H ≤ v by omega))
  · exact (read sh lo eq d₀ a₀).trans (Nat.mul_le_mul_right _ (show entry d₀ a₀ ≤ v by omega))
  exact hit.trans (Nat.mul_le_mul_right _ (show probe α rate ≤ v by omega))

end GMP.Sunset
