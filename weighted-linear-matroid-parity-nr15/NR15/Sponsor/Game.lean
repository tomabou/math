import NR15.Sponsor.Bank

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

abbrev Wallet := Mem ℕ × Pin × ℕ
def coins (r : Wallet) := r.2.2
def live (r : Wallet) := decide (0 < coins r)
def pay (w : Mem ℕ) (t : ℕ) (p : Mem ℕ) (b : Pin) (m i : ℕ) : Wallet :=
  if p i < t*w i then
    let q := fund t p i m
    (q,refresh w t q i b,m-gift t p i m)
  else (p,b,0)
def change (w : Mem ℕ) (t h : ℕ) (r : Wallet) (z : ℕ × ℕ) : Wallet :=
  if z.1 = z.2 then pay w t r.1 r.2.1 r.2.2 z.1 else (r.1,link h r.2.1 z.1 z.2,coins r)
def move (w : Mem ℕ) (e : ℕ → ℕ → ℕ) (t : ℕ) (a : Mem Bool) (h i : ℕ)
    (r : Wallet) : Wallet :=
  change w t h r (dest w e t a r.1 h r.2.1 i)

structure Fit (S H : Finset ℕ) (w : Mem ℕ) (e : ℕ → ℕ → ℕ)
    (n h t : ℕ) (p : Mem ℕ) (b : Pin) : Prop where
  limit : Limit S w t p
  trail : Trail S w e t p
  saved : Cache S H w e n h t p b

structure Turn (S H : Finset ℕ) (w : Mem ℕ) (e : ℕ → ℕ → ℕ)
    (n h t i m : ℕ) (p : Mem ℕ) (b : Pin) (r : Wallet) : Prop where
  fit : Fit S H w e n h t r.1 r.2.1
  mono : p ≤ r.1
  fall : coins r < m ∨ coins r = m ∧ (stems H h r.2.1).card < (stems H h b).card
  total : load S r.1 + coins r ≤ load S p + m
  spend : 1 + (stems H h r.2.1).card + light (coins r) + paid S H w t p ≤
    (stems H h b).card + light m + paid S H w t r.1
  use : ∀ {d U V}, Future S w e t p d U V → i ∈ U →
    due S t d p + m ≤ due S t d r.1 + coins r

theorem Fit.turn (D : SetUp S H w e n h t a) (z : Fit S H w e n h t p b)
    (v : i ∈ S) (hm : 0 < m) : Turn S H w e n h t i m p b (move w e t a h i (p,b,m)) := by
  have u := D.route z.saved v
  generalize eq : dest w e t a p h b i = r at u
  unfold move;dsimp only;rw [eq]
  unfold change; split
  next e₀ =>
    obtain ⟨g,l⟩ := u.1 e₀
    obtain ⟨y,_,o⟩ := g.short D.toDAG
    unfold pay;dsimp only;split
    next y₀ =>
      have f := gift_pos (p:=p) (i:=r.1) D.rate hm
      have j : gift t p r.1 m ≤ m := gift_le
      refine ⟨⟨fund_limit D.rate z.limit y₀,z.trail.fund D.rate y₀ l,z.saved.fund D l⟩,
        fund_ge,.inl (Nat.sub_lt hm f),?_,effort D y y₀ hm,?_⟩
      · dsimp only [coins];rw [fund_total y];omega
      intro d U V h₀ i₀
      have a₀ := h₀.short _ (h₀.protected D.toDAG g (h₀.sub i₀))
      rw [current y₀] at a₀
      dsimp only [coins]
      rw [fund_due y (Nat.mul_le_mul_left t a₀) D.rate];omega
    next y₀ =>
      refine ⟨z,le_rfl,.inl hm,Nat.add_le_add_left (Nat.zero_le _) _,?_,?_⟩
      · dsimp [coins,light];split <;> omega
      intro d U V h₀ i₀
      exact False.elim (y₀ ((o.resolve_right y₀) ▸ h₀.skip _ i₀))
  next e₀ =>
    obtain ⟨g,l⟩ := u.2 e₀
    refine ⟨⟨z.limit,z.trail,g⟩,le_rfl,.inr ⟨rfl,l⟩,le_rfl,?_,fun _ _ => le_rfl⟩
    dsimp only [coins];omega


end NR15.Sponsor
