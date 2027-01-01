import FastLDMI.Tier.Forced.Raw

/-! # Propagation of unchanged lower prices on an unmarked component -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Forced
open Visible Pass Arbor Traverse Stream Focus Polar Polar.Frontier Pulse MM MM.Schur Material
open Emit (ordinal ordinal_len)
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {a b p q m n k H : ℕ} {x y : Traverse.State V K} {t : Policy}
  {r : Axis V} {s s' : Traverse.Entry V K} {e : V ≃ Fin m}
  {es : List (Traverse.Entry V K)} {F : Jobs V K k}
  {α β : Fin k} {i j h : Fin m} {u w : Fin n}
  {A B : Sq K (m+n)} {G L : Square K m k}
  {D : Finset (Fin m)} {Z : Finset V}
  {z : Route.Locus t F} {M : Sq K m} {R : Matrix V V K}
  {X Y : Square K m k} {W : Rect K k m}
  {o : Adapt.Output K k m} {s₀ : Adapt.Stage K m}
  {f : Fin m → K} {q₀ : Fin m → ℤ}


theorem History.fiber (h : History z e D W o α.val)
    (a : Trial.Answers e F X D W) (d : Regular t F) (v : idle t e D F α)
    (q : Route.Candidate z r e R X D) :
    ∃ c : K, c ≠ 0 ∧ Adapt.travel o.step (W α) α.val = c • Stream.base e (F α) := by
  obtain ⟨Y,l,w⟩ := source v d r q.alt
  have u : insideRow e F α (column α Y) := w.symm ▸ support d e α
  have t₁ := transfer d v r α.isLt.le le_rfl u
  have b : column α X =
      column α (Pass.down (edited t r e D F) α.val α.isLt.le Y) := by
    rw [q.matrix,l,column_unshift]
  rw [← b] at t₁
  obtain ⟨c,y,g⟩ := response d v a t₁
  rw [b] at g
  exact ⟨c,y,(h.inverse a d v r _ le_rfl u g).trans (congrArg (c • ·) w)⟩

theorem History.prices (h : History z e D W o α.val)
    (d : Regular t F) (v : idle t e D F α)
    (x : Trial.region e (F α) i) (w : n ≤ α.val) :
    Adapt.prices o.step (Reform.start e (z.stage 0).q D) n i = z.prices e n i := by
  induction n with
  | zero =>
    have g : i ∉ D := fun y => v.2 ⟨_,x,by simpa using y⟩
    exact if_neg g
  | succ n ih =>
    let β : Fin k := ⟨n,w.trans α.isLt.le⟩
    have y : β < α := w
    have b := h.done.row β w
    have m := d.lower y v.1
    have u : z.prices e (n+1) =
        Sectional.raised (Trial.region e (F β)) (e (F β).item.hub) (F β).item.len
          (z.prices e n) := by
      rw [z.upper_price e β,(z.step β).unchanged _ (d.plain _ m)]
      rfl
    have j := ih (Nat.le_of_succ_le w)
    rw [Adapt.prices,Adapt.trace_step _ _ _ β,Adapt.Stage.pay_apply,b.zone,u,
      Sectional.raised]
    by_cases p : Trial.region e (F β) i
    · have f : idle t e D F β := by
        refine ⟨m,fun y₀ => ?_⟩
        exact Finset.disjoint_left.mp (d.separate y ⟨m,y₀⟩ v) p x
      rw [if_pos ((Reform.zone_at ..).mpr p),Sectional.extend_eq p,h.hub β w f,b.length,d.origin _ m]
      simp only [grow,Reform.lengths,Response.lengths,Reform.items]
      rw [← j]
    rw [if_neg (mt (Reform.zone_at ..).mp p),Sectional.extend_ne p]
    exact j

theorem History.final (h : History z e D W o α.val)
    (d : Regular t F) (v : idle t e D F α) (x : Trial.region e (F α) i) :
    o.final i = z.prices e α.val i := by
  rw [h.done.last]
  exact h.prices d v x le_rfl

end
end FastLDMI.Tier.Forced
