import GMP.Near.Scale
import GMP.Near.Owners

/-!
# Relating the physical owner height to the near-batch scale

The two logarithms are the logarithm of the global width and the
logarithm of the batch size. All per-owner accounting polynomials
are independent of the number of vertices.
-/

namespace GMP.Near.Scale

open GMP.Near.Micro

variable {n ℓ b K m a c : ℕ}

theorem levels_pos (n ℓ : ℕ) : 0 < Time.levels n ℓ := by
  unfold Time.levels
  omega

theorem jumps (n ℓ : ℕ) : jump n ≤ 2^(2*Time.levels n ℓ) := by
  have limit : Time.width (Time.width n) ≤ Nat.clog 2 (Time.width n)+1 := by
    rw [Time.width,Nat.clog_le_iff_le_pow (by decide : 1 < 2),pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by decide) _)
  unfold jump
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  unfold Time.levels
  omega

theorem period_ceiling (n ℓ : ℕ) :
    period n (Time.size n ℓ) ≤ 2^(128*Time.levels n ℓ) := by
  have b : Time.size n ℓ ≤ 2^Time.levels n ℓ :=
    (Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left b 120)
    (Nat.pow_le_pow_left (jumps n ℓ) 4)).trans_eq ?_
  rw [← pow_mul,← pow_mul,← pow_add]
  congr 1
  omega

theorem threshold (fit : m ≤ a*period n (Time.size n ℓ)) (width : K ≤ c*Time.size n ℓ) :
    Time.width (m+K)+1 ≤ (a+c+130)*Time.levels n ℓ := by
  have hb : 0 < Time.size n ℓ := Nat.succ_pos _
  have hp := levels_pos n ℓ
  have lo := width.trans (Nat.mul_le_mul_left _ (period_large n hb))
  have le : m+K ≤ (a+c)*period n (Time.size n ℓ) := by rw [Nat.add_mul]; omega
  have upper := le.trans (Nat.mul_le_mul (Nat.lt_two_pow_self (n := a+c)).le (period_ceiling n ℓ))
  rw [← pow_add] at upper
  have ex : Time.width (m+K) ≤ a+c+128*Time.levels n ℓ+1 := by
    rw [Time.width,Nat.clog_le_iff_le_pow (by decide : 1 < 2),pow_succ']
    exact Nat.mul_le_mul_left 2 upper
  have base := Nat.le_mul_of_pos_right (a+c) hp
  rw [Nat.add_mul (a+c)]
  omega

theorem interaction {p d : ℕ}
    (fit : m ≤ a*period n (Time.size n ℓ)) (width : K ≤ c*Time.size n ℓ)
    (cap : p ≤ c*Time.levels n ℓ^d) :
    Owners.effort (Owners.shape (m+K),p)+1 ≤
      (a+c+130+c)*Time.levels n ℓ^(d+1) := by
  have x := threshold fit width
  have y := cap.trans (Nat.mul_le_mul_left c
    (Nat.pow_le_pow_right (levels_pos n ℓ) (Nat.le_succ _)))
  have z := x.trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (Nat.succ_ne_zero d) _))
  change Time.width (m+K)+p+1 ≤ _
  rw [Nat.add_mul (a+c+130)]
  simp only [Nat.succ_eq_add_one] at y z
  omega

end GMP.Near.Scale

namespace GMP.Near.Scale

open GMP.Near.Micro
open GMP.Near.Bins (Network Snapshot owners file Depot)
open GMP.Near.Aggregate (Formed feed)

def burden (r : Owners.Rates) (m C : ℕ) :=
  r.setup+r.book.price (Owners.shape m,C)+12*Time.width m+20

variable {E : Type} {k n ℓ b K m a c C : ℕ} {p : Filter.Pack E}
  {g : Bins.Access E} {rev : Bool} {r : Owners.Rates}

theorem burden_bound (h : Owners.Bounds p g rev r) (a c d : ℕ) :
    ∃ A D : ℕ, ∀ n ℓ m K C, m ≤ a*period n (Time.size n ℓ) →
      K ≤ c*Time.size n ℓ → C ≤ c*Time.levels n ℓ^d →
      burden r (m+K) C ≤ A*Time.levels n ℓ^D := by
  have bound := (((Poly.const _ r.setup).add h.paid.poly).add
    ((Poly.const _ 12).mul Owners.level)).plus 20
  obtain ⟨B,t,est⟩ := bound
  refine ⟨B*(a+c+130+c)^t,(d+1)*t,?_⟩
  intro n ℓ m K C fit width cost
  have le := interaction fit width cost
  refine (est (Owners.shape (m+K),C)).trans ?_
  rw [Nat.mul_assoc,pow_mul]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le t)).trans_eq
    (congrArg (B*·) (mul_pow _ _ _))

theorem charged (r : Owners.Rates) (m C : ℕ) :
    r.book.opening (Owners.shape m,C) ≤ burden r m C ∧
      r.book.activate (Owners.shape m,C)+14 ≤ burden r m C ∧
      r.book.consult (Owners.shape m,C)+12 ≤ burden r m C := by
  unfold burden Owners.Book.price
  omega

theorem initial_cost (r : Owners.Rates) (m C : ℕ) (z : Depot) (hn : 0 < n) :
    Owners.openingCost r C m z ≤ burden r m C*(n+owners (file z)+Bins.length z) := by
  let L := n+owners (file z)+Bins.length z
  have a := (charged r m C).1
  have le : owners (file z)+Bins.length z+1 ≤ L := by unfold L; omega
  have budget : 12*Time.width m+1 ≤ (12*Time.width m+1)*L := Nat.le_mul_of_pos_right _ (by omega)
  have cut := Nat.mul_le_mul_left (r.setup+r.book.opening (Owners.shape m,C)+7) le
  have cover : r.setup+r.book.opening (Owners.shape m,C)+7+(12*Time.width m+1) ≤ burden r m C :=
    by unfold burden Owners.Book.price; omega
  refine le_trans ?_ (Nat.mul_le_mul_right L cover)
  rw [Nat.add_mul]
  unfold Owners.openingCost Owners.setupPrice
  omega

theorem raw_query {N : Network} {u : Aggregate.Axes} {z : Depot} {t : Owners.Header}
    (h : Owners.Good (feed N.g u) z m t) (r : Owners.Rates) (C : ℕ) :
    (Owners.Account.mk t r.book C).fee ≤ burden r m C := by
  change r.book.consult (t.2.1,C)+12 ≤ _
  rw [h.exact]
  exact (charged _ _ _).2.2

end GMP.Near.Scale

/-!
# Epoch charges of the geometric implementation
-/

namespace GMP.Near.Scale

open GMP.Near.Bins
open GMP.Near.Aggregate (Formed feed)

variable {k n ℓ b K m a c C A B P N Z : ℕ}

theorem epoch_toll (w : 0 < b) (hc : K ≤ c*b) (le : a+14 ≤ A) :
    b*(N*(a*(K+1)^4+12+2)+1) ≤ (A*(c+1)^4+1)*mass b N Z := by
  have lo : K+1 ≤ (c+1)*b := by rw [Nat.succ_mul]; omega
  have mark : 1 ≤ (K+1)^4 := Nat.one_le_pow _ _ (Nat.succ_pos K)
  have cost : a*(K+1)^4+12+2 ≤ A*((c+1)*b)^4 := by
    refine le_trans ?_ (Nat.mul_le_mul le (Nat.pow_le_pow_left lo 4))
    rw [Nat.add_mul]
    omega
  rw [Nat.mul_succ b,Nat.succ_mul]
  refine Nat.add_le_add ?_ (lower w)
  apply le_trans (Nat.mul_le_mul_left b (Nat.mul_le_mul_left N cost))
  rw [mul_pow,Nat.mul_left_comm N A,Nat.mul_left_comm b A,
    Nat.mul_left_comm N ((c+1)^4),Nat.mul_left_comm b ((c+1)^4),
    Nat.mul_left_comm b N,← pow_succ',← Nat.mul_assoc A]
  exact Nat.mul_le_mul_left _ (charge w (by decide))

variable {z : Depot} {t : Owners.Header} {r : Owners.Rates} {s : Source k} {M : Method k}
  {u : Aggregate.Axes} {g : Network} {U : Short.Menu} {v : Cuts} {F : ℕ}

theorem toll (good : Owners.Good (feed g.g u) z m t) (r : Owners.Rates)
    (w : 0 < b) (hc : K ≤ c*b) (C : ℕ) :
    b*Owners.installationPrice (Owners.Account.mk t r.book C) K ≤
      (burden r m C*(c+1)^4+1)*mass b (owners (file z)) (Bins.length z) := by
  change b*(t.1*(r.book.activate (t.2.1,C)*(K+1)^4+12+2)+1) ≤ _
  rw [good.count,good.exact]
  exact epoch_toll w hc (charged r m C).2.1

theorem Parameters.geometric (h : Parameters s b) (data : Formed M F s u g)
    (fileOK : Records (feed g.g u) (file z)) (parts : u.2.2 = b^20)
    (ok : Short.Ordered U z v)
    (cuts : U.width ≤ c*b) (copies : U.copies ≤ c*b^17)
    (pick : B ≤ c*b) (gate : P+1 ≤ c*b) (r₀ : Rates)
    (good : Owners.Good (feed g.g u) z m t) (r : Owners.Rates) (C A : ℕ) :
    b*Catalog.statePrice r₀ z U v A B
      (Owners.installationPrice (Owners.Account.mk t r.book C) U.width) P ≤
      (weight r₀ A c (burden r m C*(c+1)^4+1)*(2*F+2))*rowsCost s b := by
  have sized : Sizes (z,v) b c U.copies := by
    refine ⟨h.positive,?_,ok.table.width.le.trans cuts,copies⟩
    rw [Bins.parts,fileOK.header]
    exact parts
  rw [Nat.mul_assoc]
  exact (Scale.state r₀ ok sized pick gate (toll good r h.positive cuts C)).trans
    (Nat.mul_le_mul_left _ (h.mass data fileOK))

end GMP.Near.Scale
