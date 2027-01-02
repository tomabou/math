import NR15.Sponsor.Hold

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

/-- Requests include the cell with an incomplete deposit. -/
def want (w : Mem ℕ) (t : ℕ) (p : Mem ℕ) (i : ℕ) := min (w i) (top t p i + 1)

structure Future (S : Finset ℕ) (w : Mem ℕ) (e : ℕ → ℕ → ℕ)
    (t : ℕ) (p d : Mem ℕ) (U V : Finset ℕ) : Prop where
  skip : ∀ i ∈ U, p i < t*w i
  sub : U ⊆ V
  short : ∀ i ∈ V, want w t p i ≤ d i
  step : ∀ i ∈ V, ∀ k < want w t p i, e i k ≠ i → e i k ∈ V

theorem want_mono (u : p ≤ q) : want w t p ≤ want w t q :=
  fun _ => min_le_min le_rfl (Nat.succ_le_succ (top_mono t u _))

theorem Future.down (f : Future S w e t q d U V) (u : p ≤ q) :
    Future S w e t p d U V :=
  ⟨fun i y => (u i).trans_lt (f.skip _ y),f.sub,fun i y => (want_mono u i).trans (f.short _ y),
    fun i y k v => f.step i y k (v.trans_le (want_mono u i))⟩

theorem current (g : p i < t*w i) : want w t p i = top t p i + 1 := min_eq_right (top_lt g)

theorem Future.protected (D : DAG S H w e) (f : Future S w e t p d U V)
    (z : Path S w e t p i j) (r : i ∈ V) : j ∈ V := by
  induction z with
  | refl => exact r
  | @edge i y g =>
    obtain ⟨h₁,l,_,_,h₂,_⟩ := D.blocked y g
    rw [h₁]
    exact f.step _ r _ (by rw [current l];omega) (h₁ ▸ h₂.ne)
  | trans _ _ a₀ b₀ => exact b₀ (a₀ r)

theorem load_sum (S : Finset ℕ) (p : Mem ℕ) (i : ℕ) (y : i ∈ S) :
    load S p = p i + load (S.erase i) p := (add_sum_erase S p y).symm

theorem load_diff {p q : Mem ℕ} (v : i ∈ S) (z : ∀ j, j ≠ i → p j = q j) :
    load S p + q i = load S q + p i := by
  have m : load (S.erase i) p = load (S.erase i) q :=
    sum_congr rfl (fun j u => z j (mem_erase.mp u).1)
  rw [load_sum S p i v,load_sum S q i v,m];omega

theorem fund_total (v : i ∈ S) :
    load S (fund t p i m) = load S p + gift t p i m := by
  have j := load_diff (p:=fund t p i m) (q:=p) v (fun _ u => store_other _ _ u)
  rw [fund_at] at j;omega

theorem fund_due (v : i ∈ S) (z : cap t p i ≤ t*d i) (ht : 0 < t) :
    due S t d (fund t p i m) = due S t d p + gift t p i m := by
  have f : fund t p i m i ≤ t*d i := (fund_cap ht).trans z
  have g : p i ≤ t*d i := (cap_gt ht).le.trans z
  have j := load_diff (p:=fun j => min (t*d j) (fund t p i m j))
    (q:=fun j => min (t*d j) (p j)) v
    (fun j u => by rw [fund,store_other _ _ u])
  rw [min_eq_right f,min_eq_right g,fund_at] at j
  change load S (fun j => min (t*d j) (fund t p i m j)) =
    load S (fun j => min (t*d j) (p j)) + gift t p i m
  omega


end NR15.Sponsor
