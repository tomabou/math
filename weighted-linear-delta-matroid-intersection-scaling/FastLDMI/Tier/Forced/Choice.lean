import FastLDMI.Tier.Forced.Price

/-! # The preferred old hub is minimal, and clipping leaves its fan unchanged -/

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


def Thin (z : Route.Locus t F) :=
  ∀ α : Fin k, tiny t F α → ∀ i ∈ (F α).item.scope, (F α).item.row i ≠ 0 →
    (z.stage α).q i ≤ (z.stage α).q (F α).item.hub + 2*(F α).item.len

theorem History.ready (h : History z e D W o α.val)
    (d : Regular t F) (v : idle t e D F α) :
    Polar.Ready o.final (e (F α).origin) (Stream.base e (F α)) := by
  have p := (z.step α).ready e
  refine ⟨p.unit,fun i t => ?_⟩
  have b : Trial.region e (F α) i := by
    by_contra x
    exact t (support d e α i x)
  have e₀ : Trial.region e (F α) (e (F α).origin) := by simp [Trial.region,(d.good _).origin]
  rw [h.final d v e₀,h.final d v b]
  exact p.downward i t

theorem History.trim (h : History z e D W o α.val) (w : Thin z)
    (d : Regular t F) (v : idle t e D F α) :
    trimFan o.final (e (F α).origin) (F α).item.len (Stream.base e (F α)) =
      Stream.base e (F α) := by
  ext j
  by_cases x : Stream.base e (F α) j = 0
  · rw [trim_zero _ _ _ x,x]
  have b : Trial.region e (F α) j := by
    by_contra y
    exact x (support d e α j y)
  have e₀ : Trial.region e (F α) (e (F α).origin) := by simp [Trial.region,(d.good _).origin]
  rw [trimFan,h.final d v e₀,h.final d v b,if_pos]
  right
  simp only [Route.Track.prices,Function.comp_apply,Equiv.symm_apply_apply,d.origin α v.1]
  exact w α v.1 _ b x

theorem History.choice (h : History z e D W o α.val)
    (a : Trial.Answers e F X D W) (d : Regular t F) (v : idle t e D F α)
    (q : Route.Candidate z r e R X D) :
    Pivots o.final (Adapt.travel o.step (W α) α.val) (e (F α).origin) := by
  obtain ⟨c,n,u⟩ := h.fiber a d v q
  rw [u,Pivots.scale n]
  have p := h.ready d v
  exact ⟨p.unit.trans_ne one_ne_zero,p.downward⟩

def appropriate (e : V ≃ Fin m) (F : Jobs V K k) (α : Fin k)
    (W : Rect K k m) (o : Adapt.Output K k m) (s : Adapt.Stage K m) :=
  Adapt.AtRow true (Adapt.travel o.step (W α) α.val)
    o.final (Reform.zones e F α) (Reform.lengths F α) s

theorem History.same (h : History z e D W o α.val)
    (a : Trial.Answers e F X D W) (d : Regular t F) (w : Thin z) (v : idle t e D F α)
    (q : Route.Candidate z r e R X D)
    (p : appropriate e F α W o s₀) (u : s₀.hub = e (F α).origin) :
    s₀.norm = Stream.base e (F α) := by
  obtain ⟨c,n,b⟩ := h.fiber a d v q
  have y := h.ready d v
  unfold appropriate at p
  rw [p.valid.2.1,p.extract,Adapt.selected_divided,u,b,divided_scale n,divided,y.unit,
    inv_one,one_smul]
  exact h.trim w d v

end
end FastLDMI.Tier.Forced
