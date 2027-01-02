import NR15.Tier.TkHeader
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chamber.Vault
open NR53 Front Phys Classical
variable {F : Type} [Field F] {i j k n m h q l p t r a b : ℕ}
    {u v w : Pile F} {z : Agenda F} {count date : ℕ → ℕ}
    {sp : Spine F}
variable {c y : Store F} {s s' : Sheet} {f : Piece F} {x : Library F}

def extend (c : Store F) (h : ℕ) (first : Cell F) (q : ℕ) (sp : Spine F)
    (date : ℕ → ℕ) (t m : ℕ) :=
  put c (Spine.length sp date m t) (h + (m - Spine.start sp)) ((h,q),first,sp)

theorem row_eq {d : ℕ → ℕ} (e : ∀ j < m, d j = date j)
    (l : Spine.start sp ≤ k) (r : k < m) : Spine.row sp d k = Spine.row sp date k := by
  have z : k - 1 < m := by omega
  have p : Spine.start sp < m := l.trans_lt r
  simp only [Spine.row,Spine.length,Spine.totals,e _ p,e _ r,e _ z]

theorem extend_fits (g : Spine.Run sp u count date t v)
    (k : ℕ) (l : u.2.1 ≤ k) (b : k < v.2.1)
    (r : ∀ j < count t, s' q j = date j)
    (e : count t ≤ 2*n) (a : Cell F) :
    Fits n (q+1) s' v k ((u.2.1,q),a,sp) := by
  intro y z
  let j := Spine.start sp + (k-u.2.1)
  have p : Spine.start sp ≤ j := Nat.le_add_right ..
  have u₀ := g.ht
  have w : j < count t := by unfold j;omega
  have f : ∀ i < count t, y q i = date i :=
    fun i h => (z _ (Nat.lt_succ_self _) _ (h.trans_le e)).trans (r _ h)
  rw [read,ite_eq_right (not_lt.mpr l)]
  change Spine.row sp (y q) j = _
  rw [row_eq f p w,← g.new j p w]
  congr 1
  unfold j
  omega

theorem extend_valid (g : Spine.Run sp u count date t v)
    (r : ∀ j < count t, s' q j = date j)
    (e : count t ≤ 2*n) (l : Agrees n q s s')
    (m : Valid n q s c w) (a : Cell F) (d₀ : w.2.1 ≤ u.2.1)
    (d₁ : ∀ i < w.2.1, item u i = item w i)
    (d₂ : ∀ i, w.2.1 ≤ i → i < u.2.1 → a = item u i) :
    Valid n (q+1) s' (extend c u.2.1 a q sp date t (count t)) v := by
  have y : w.2.1 ≤ v.2.1 := by rw [g.ht];omega
  have z (i) (h : i < w.2.1) := (g.past _ (h.trans_le d₀)).trans (d₁ _ h)
  rw [extend,← g.len,← g.ht,put]
  split
  next b =>
    rw [m.depth] at b
    apply append_valid m l b z
    intro i p b
    by_cases l : i < u.2.1
    · intro d _
      rw [read,ite_eq_left l,g.past _ l]
      exact d₂ _ p l
    exact extend_fits g i (not_lt.mp l) b r e a
  next b =>
    rw [m.depth] at b
    have q₀ := le_antisymm (not_lt.mp b) y
    exact change_valid m l (.inl q₀) fun i p => z _ (p.trans_eq q₀)

end NR15.Chamber.Vault
