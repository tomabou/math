import Rank2.OnlineMatrix.Source

/-! The index walks, copies and emitted operations are all paid along
the executed path, even when a matrix has no rows or no columns. -/
set_option autoImplicit false
namespace Rank2.Online.Ordinal
variable {N w p a s c l v : ℕ}

theorem payment (hc : 8 ≤ c) (ha : 1 ≤ a)
    (hl : l ≤ c*a*rate (N+(3*(p+a)+s+w)))
    (hv : v ≤ 4*a*rate (N+(3*(p+a)+s+w))) :
    Credit N c 0 (3*(p+a)+s+w) (l+v+(p+w)+512) := by
  let z := rate (N+(3*(p+a)+s+w))
  have hr : 16384 ≤ z := rate_large _
  have he : p+w+512 ≤ (p+w+1)*z := by
    have hb := Nat.mul_le_mul_left (p+w) (show 1 ≤ z by omega)
    rw [Nat.mul_one] at hb
    rw [Nat.succ_mul]
    omega
  have h : c*a+4*a+(p+w+1) ≤ c*(3*(p+a)+s+w) := by
    have ht := Nat.mul_le_mul_right a hc
    have hp := Nat.mul_le_mul_right p hc
    have hw := Nat.mul_le_mul_right w hc
    simp only [Nat.mul_add c,Nat.mul_left_comm c 3]
    omega
  apply le_trans _ (Nat.mul_le_mul_right z (h.trans (Nat.le_add_right _ 0)))
  rw [Nat.add_assoc (l+v), Nat.add_mul _ (p+w+1),Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add hl hv) he

variable {I J T : Type} [Address I] [Address J] [Address T]
    [Fintype I] [Fintype J] [Fintype T] [Listing I] [Listing J] [Listing T]

theorem index_bound (I : Type) [Address I] [Fintype I] [Listing I]
    (hc : Listing.fee I+1 ≤ c) (hn : (Names.fixed I).n ≤ N) :
    (Names.index I).work ≤ c*((Names.fixed I).n+1)*rate N := by
  rw [Names.count] at hn ⊢
  exact (Names.index_work I hn).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc))

theorem index_three (I J T : Type) [Address I] [Address J] [Address T]
    [Fintype I] [Fintype J] [Fintype T] [Listing I] [Listing J] [Listing T]
    (hc : 8+Listing.fee I+Listing.fee J+Listing.fee T ≤ c)
    (hn : area (Names.fixed I).n (Names.fixed J).n (Names.fixed T).n ≤ N) :
    (Names.index I).work+(Names.index J).work+(Names.index T).work ≤
      c*area (Names.fixed I).n (Names.fixed J).n (Names.fixed T).n*rate N := by
  unfold area rect at hn ⊢
  have h := Nat.add_le_add (Nat.add_le_add
    (index_bound (N:=N) (c:=c) I (by omega) (by omega))
    (index_bound (N:=N) (c:=c) J (by omega) (by omega)))
    (index_bound (N:=N) (c:=c) T (by omega) (by omega))
  apply h.trans
  rw [← Nat.add_mul,← Nat.add_mul,← Nat.mul_add,← Nat.mul_add]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))

theorem index_two (I J : Type) [Address I] [Address J]
    [Fintype I] [Fintype J] [Listing I] [Listing J]
    (hc : 8+Listing.fee I+Listing.fee J ≤ c)
    (hn : two (Names.fixed I).n (Names.fixed J).n ≤ N) :
    (Names.index I).work+(Names.index J).work ≤
      c*two (Names.fixed I).n (Names.fixed J).n*rate N := by
  unfold two rect at hn ⊢
  have h := Nat.add_le_add
    (index_bound (N:=N) (c:=c) I (by omega) (by omega))
    (index_bound (N:=N) (c:=c) J (by omega) (by omega))
  apply h.trans
  rw [← Nat.add_mul,← Nat.mul_add]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))

end Rank2.Online.Ordinal

