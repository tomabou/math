import NR53.InitLabPeriodTrim
import NR53.InitLabPeriodVirtual

/-! Inspect a rebuilt stack at any visible depth. All higher cards retain their recorded coefficients, pins and matrix handles. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n D d e u r m N t k a b l : ℕ} {x y : Cabinet F} {h g z : Pile F}
  {i j : Fin n}
open Matrix Bands
open scoped Classical
variable {p s : Fin n → ℤ} {L : Set (Fin n)} {γ : Fin n → Bool}
  {b : Fin n}
open Phys.Bands.Level Tables
variable {C : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {H : ℕ}

section
variable {a : Tables}

def SeenTo (a : Tables) (d : ℕ) (L : Set (Fin n)) :=
  ∀ i ∈ L, inVirtual a i.val = true → d ≤ depths a i.val

theorem kept_past (x : Cabinet F) (e : inVirtual a i.val ≠ true) (d : ℕ) :
    past (trimmed n a x) d i = past x d i := by
  rw [past,trimmed_at,rebuilt,ite_eq_right e]
  rfl

theorem reroot_past (x : Cabinet F) (u : inVirtual a i.val = true)
    (l : d ≤ depths a i.val) :
    Pile.Same (reroot i.val (owners a i.val) (depths a i.val - d) (past x d i))
      (past (trimmed n a x) d i) := by
  induction d with
  | zero =>
    rw [Nat.sub_zero,past,Function.iterate_zero_apply,past,Function.iterate_zero_apply,
      trimmed_at,rebuilt,ite_eq_left u]
    exact Pile.Same.refl _
  | succ d ih =>
    have m := ih (Nat.le_of_succ_le l)
    rw [show depths a i.val-d = (depths a i.val-(d+1))+1 by omega] at m
    rw [past_lower,past_lower]
    exact (reroot_prev _ _ _ _).trans (m.prev (by rw [reroot_height];omega))

theorem seen_length (x : Cabinet F) (v : SeenTo a d L) (e : i ∈ L) :
    (past (trimmed n a x) d i).1 = (past x d i).1 := by
  by_cases w : inVirtual a i.val = true
  · exact (reroot_past x w (v i e w)).len.symm.trans (reroot_len ..)
  rw [kept_past x w]

theorem seen_upper (x : Cabinet F) (v : SeenTo a (d+1) L) (e : i ∈ L)
    (h : 0 < (past x d i).2.1) :
    0 < (past (trimmed n a x) d i).2.1 ∧
      Pile.top (past (trimmed n a x) d i) = Pile.top (past x d i) := by
  by_cases w : inVirtual a i.val = true
  · have l := v i e w
    have m := reroot_past x w (Nat.le_of_succ_le l)
    rw [show depths a i.val-d = (depths a i.val-(d+1))+1 by omega] at m
    have y : 0 < (reroot i.val (owners a i.val) ((depths a i.val-(d+1))+1)
        (past x d i)).2.1 := by rw [reroot_height];omega
    exact ⟨y.trans_eq m.height,(m.last y).symm.trans (reroot_top ..)⟩
  rw [kept_past x w]
  exact ⟨h,rfl⟩

end

/-! A visible component either stops exactly at one virtual pivot or all its axes can expose the next original card. -/
theorem visible_next (q : Verified x C root s) (z : r ≤ n)
    (w : SeenTo (tables n r D H x) d (cell x d j))
    (g : ¬Virtual r H x D d j) :
    SeenTo (tables n r D H x) (d+1) (cell x d j) := by
  intro i e h
  have b := w i e h
  obtain ⟨k,t,c,v⟩ := (in_virtual q z).mp h
  have l := (q.member_data c.1 v r H).1
  rcases b.eq_or_lt with a|a
  · have t₀ : d = t := a.trans l
    rw [← t₀] at c v
    have b₀ : j = k := Fin.ext (e.2.symm.trans v.2)
    exact False.elim (g (b₀.symm ▸ c))
  exact a

theorem visible_card (q : Verified x C root s) (z : r ≤ n)
    (c : Virtual r H x D d j) (e : i ∈ cell x d j) :
    Pile.Same (virtualPile F i.val j.val (past x d j).1)
      (past (trimmed n (tables n r D H x) x) d i) := by
  have v := (in_virtual q z).mpr ⟨j,d,c,e⟩
  obtain ⟨l,a,_⟩ := q.member_data c.1 e r H
  have m := reroot_past x v l.ge
  rw [l,Nat.sub_self,a,reroot_zero] at m
  obtain ⟨_,_,g,_⟩ := q.branch e
  rw [g.size _ e] at m
  exact m

theorem visible_height (q : Verified x C root s)
    (e : i ∈ cell x d j) (v : (past x d i).2.1 = 0) (z : r ≤ n)
    (a : SeenTo (tables n r D H x) d (cell x d j)) :
    (past (trimmed n (tables n r D H x) x) d i).2.1 = 0 := by
  by_cases b : inVirtual (tables n r D H x) i.val = true
  · have y := a i e b
    rw [depth_at] at y
    have f := rebuilt_true q z b
    rw [past_depth] at v
    unfold Level.depth at v
    omega
  rw [kept_past x b]
  exact v

/-! Replacing a physical cut by the one-card leaf preserves the pivot inheritance rule on all surviving branches. -/
theorem tree_aux (q : Verified x C root s) (z : r ≤ n) {u : Fin n → Pile F}
    (f : Bands.Tree γ u L j) (d : ℕ) (e : u = past x d) (m : L = cell x d j)
    (a : SeenTo (tables n r D H x) d L) :
    Bands.Tree γ (past (trimmed n (tables n r D H x) x) d) L j := by
  induction f generalizing d with
  | @flat u L j g b h =>
    subst u L
    exact .flat g b (fun i w => visible_height q w (h i w) z a)
  | @more u L j g b h l _ y ih =>
    subst u L
    by_cases v : Virtual r H x D d j
    · exact (virtual_tree (F:=F) g b (past x d j).1).change
        (fun i u => Or.inr (visible_card q z v u))
    have w := visible_next q z a v
    have k (i) (m : i ∈ cell x d j) := seen_upper x w m (h _ m)
    have r₀ (t : Fin n) :
        childAt (past (trimmed n (tables n r D H x) x) d) (cell x d j) t =
          childAt (past x d) (cell x d j) t := by
      ext i
      refine and_congr_right fun e => ?_
      rw [(k i e).2]
    refine .more g b (fun i m => (k i m).1) (fun i m => by rw [(k i m).2];exact l i m)
      ?_ (fun t => by rw [r₀];exact y t)
    intro t u
    rw [r₀] at u ⊢
    obtain ⟨i,m⟩ := u
    have b₀ := h i m.1
    rw [past_depth] at b₀
    have g₀ : i ∈ cell x (d+1) t :=
      ⟨by omega,(next_label x i d).symm.trans m.2⟩
    rw [← past_lower]
    exact ih t ⟨i,m⟩ (d+1) (past_lower ..).symm ((q.layer d).part m.1 g₀).symm
      (fun i e => w i e.1)

theorem Verified.trimmed_order (q : Verified x C root s) (z : r ≤ n) (D H : ℕ) :
    Ordered n (trimmed n (tables n r D H x) x) := by
  intro i
  have a : i ∈ cell x 0 (currentPin n x i) := ⟨Nat.zero_le _,q.names i⟩
  exact tree_aux (D:=D) (H:=H) q z (q.order i) 0 rfl
    (first_cell q.names a).2.symm (fun _ _ _ => Nat.zero_le _)

theorem trimmed_sums
    (a : ∀ i : Fin n, Pile.Sums i.val (x.2 i.val)) (v : Tables) :
    ∀ i : Fin n, Pile.Sums i.val ((trimmed n v x).2 i.val) := by
  intro i
  rw [trimmed_at,rebuilt]
  split
  · exact reroot_sums (F:=F) _ _ _ _
  exact a i

end NR53.Branched.Rescan.Period
