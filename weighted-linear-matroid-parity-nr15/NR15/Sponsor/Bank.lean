import NR15.Sponsor.Protected

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Sponsor

open NR53 NR15.Run NR15.WP NR15.WP.Union Finset
variable {F X Y Z : Type} [Field F] [DecidableEq F]
  {n h i j k m l t u v r s : ℕ} {S H U V : Finset ℕ} {x : X}
  {w p q d f g : Mem ℕ} {e : ℕ → ℕ → ℕ} {a : Mem Bool}
  {b c : Pin}
variable {D : SetUp S H w e n h t a} {C : Cache S H w e n h t p b}

theorem due_mono (u : p ≤ q) : due S t d p ≤ due S t d q :=
  sum_le_sum fun i _ => min_le_min le_rfl (u i)

theorem due_le : due S t d p ≤ t*load S d := by
  rw [load,mul_sum]
  exact sum_le_sum fun _ _ => min_le_left ..

theorem cells_le : t*load S (top t p) ≤ load S p := by
  rw [load,mul_sum]
  exact sum_le_sum fun _ _ => Nat.mul_div_le _ _

theorem want_le : load S (want w t p) ≤ load S (top t p) + S.card := by
  rw [load,load]
  simpa [sum_add_distrib] using (sum_le_sum (s:=S) (f:=want w t p) (g:=fun i => top t p i + 1)
    (fun _ _ => min_le_right ..))

def light (m : ℕ) := if m = 0 then 0 else 1

theorem effort (D : SetUp S H w e n h t a) (v : i ∈ S) (y : p i < t*w i)
    (g : 0 < m) :
    let q := fund t p i m
    let c := refresh w t q i b
    1 + (stems H h c).card + light (m - gift t p i m) + paid S H w t p ≤
    (stems H h b).card + light m + paid S H w t q := by
  let q := fund t p i m
  have x : p ≤ q := fund_ge
  have top₁ : load S (top t p) + 1 + light (m - gift t p i m) ≤
      load S (top t q) + light m := by
    have diff := load_diff (p:=top t q) (q:=top t p) v (fun j l => by
      rw [top,top,show q j = p j from store_other _ _ l])
    have u := top_mono t x i
    have z : gift t p i m < m → top t q i = top t p i + 1 := (top_paid D.rate).2
    rw [show light m = 1 from ite_eq_right g.ne'];unfold light;split
    · exact by have h : load S (top t p) ≤ load S (top t q) := sum_le_sum fun j _ => top_mono t x j;omega
    next v => have y := z (by omega); omega
  have sub : fully S w t p ⊆ fully S w t q := by
    intro j u
    exact mem_filter.mpr ⟨(mem_filter.mp u).1,(mem_filter.mp u).2.trans (x j)⟩
  have y₁ : (stems H h (refresh w t q i b)).card + H.card*(fully S w t p).card ≤
      (stems H h b).card + H.card*(fully S w t q).card := by
    unfold refresh; split
    · exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (card_le_card sub)) _
    next ne =>
      have u : fully S w t p ⊂ fully S w t q := by
        refine ⟨sub,fun a₀ => y.not_ge ?_⟩
        exact (mem_filter.mp (a₀ (mem_filter.mpr ⟨v,le_of_not_gt ne⟩))).2
      have z := Nat.mul_le_mul_left H.card (Nat.succ_le_of_lt (card_lt_card u))
      rw [Nat.succ_eq_add_one,mul_add,mul_one] at z
      have : (stems H h clear).card ≤ H.card := card_le_card (filter_subset ..)
      omega
  exact (show 1 + (stems H h (refresh w t q i b)).card + light (m - gift t p i m) +
    paid S H w t p ≤ (stems H h b).card + light m + paid S H w t q by unfold paid;omega)


end NR15.Sponsor
