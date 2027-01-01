import FastLDMI.Armed.Limit

open Matrix Finset Sum
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Armed
open Arbor Polar Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {D J : Finset V} {R S : Rep V K} {T : Table V K} {r s : U} {A : Matrix V V K}

open Small Isle Tier.Sectional
variable [DecidableEq K] {τ : Twig V K} {t n : ℕ} {w z : ℤ}

theorem short (c : Tier.Clipped n .empty (inside C) h (.fork l f b a)) (d : C.card < n) :
    Tier.ShortRow (inside C) h l f b.q := by
  cases c with
  | fork _ y _ =>
    apply y
    have e : Tier.Inventory.size (inside C) = C.card := by
      unfold Tier.Inventory.size
      congr 1
      ext i; simp [inside]
    rw [e]; exact d
  | held _ e _ => cases e

theorem upper (p : Alt P.mat) (a : Branch P (inside C) h q L l f x.toBed M)
    (k : Tier.ShortRow (inside C) h l f x.q)
    (b : Target t P D C x.q M (total (whole t (C ∩ D)) C x + 5)) :
    Target t P D C q L (tally (whole t (C ∩ D)) C h (.fork l f x.toBed x.nodes)) := by
  intro U _ _ e v c r s g w z r₀ s₀
  obtain ⟨r',s',y,d,u⟩ := g.down a v p c
  have n : e r ≠ e s := v.inj.ne (Ne.symm g.1)
  have l₀ := load_step a (v.mem r) (v.mem s) n d u r₀ s₀ k t
  have w₀ := b v c y (min_le_right (w+l) _) (min_le_right (z+l) _)
  rw [tally,whole,if_pos (inter_subset_left : C ∩ D ⊆ C)]
  rw [burn_eq (fee P D e) q x.q (e r) (e s) (e r') (e s') w z l,mul_add]
  unfold total at w₀
  omega

theorem chain (p : Alt P.mat) (t : ℕ) (u : (C ∩ D).Nonempty) (d : C.card < n)
    (y : Real P (inside C) h q L τ)
    (c : Tier.Clipped n .empty (inside C) h τ) :
    Target t P D C q L (tally (whole t (C ∩ D)) C h τ) := by
  induction τ generalizing C h q L with
  | point | pair =>
    have a := y.face p
    apply small_target
    · intro I _ _ e v
      obtain ⟨j,l⟩ := v.fill _ a.center
      exact (a.good v j l).toSafe
    simp [tally]
  | fork l f b a ih =>
    cases y with
    | @fork _ _ _ _ _ _ _ M _ w kids =>
      apply upper (x:=⟨b,a⟩) p w (short c d)
      refine lower p u w.low t 5 (fun i => ?_) ?_
      · have := decrease w i; dsimp only; omega
      intro i r g
      obtain ⟨k,j⟩ := mem_sons.mp r
      have e := kids i k
      have m := clipped_kids c k
      rw [j,← part_def] at e m
      intro I _ _ ρ s
      exact ih i g ((decrease w i).trans d) e m s

theorem complete (p : Alt P.mat) (t : ℕ) (u : (C ∩ D).Nonempty) (d : C.card < n)
    (y : Forest P (inside C) x L) (c : Tier.Normal n .empty (inside C) x) :
    Target t P D C x.q L (total (whole t (C ∩ D)) C x) := by
  have a : Target t P D C x.q L (total (whole t (C ∩ D)) C x + (0:ℕ)) := by
    refine lower p u y.toSurface t 0 ?_ ?_
    · intro i; have := card_le_card (smaller C x.m i); omega
    intro i r g
    obtain ⟨k,j⟩ := mem_sons.mp r
    have e := y.stored i k
    have m := c i k
    rw [j,← part_def] at e m
    intro I _ _ ρ s
    exact chain p t g ((card_le_card (smaller C x.m i)).trans_lt d) e m s
  intro I _ _ ρ s
  simpa only [Nat.cast_zero,add_zero] using a s


end
end FastLDMI.Armed
