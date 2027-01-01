import FastLDMI.Tier.Forced.Source

/-! # Partial adaptive plan with unchanged choices on the unmarked prefix -/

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


def insideRow (e : V ≃ Fin m) (F : Jobs V K k) (α : Fin k) (x : Fin m → K) :=
  ∀ i, ¬Trial.region e (F α) i → x i = 0

structure History (z : Route.Locus t F) (e : V ≃ Fin m) (D : Finset (Fin m))
    (W : Rect K k m) (o : Adapt.Output K k m) (n : ℕ) : Prop where
  done : Adapt.Done true W (Reform.zones e F) (Reform.lengths F)
    (Reform.start e (z.stage 0).q D) o n
  hub : ∀ i : Fin k, i.val < n → idle t e D F i → (o.step i).hub = e (F i).origin
  row : ∀ i : Fin k, i.val < n → idle t e D F i → (o.step i).norm = Stream.base e (F i)

theorem History.inside (h : History z e D W o n) (a : Trial.Answers e F X D W)
    (g : α.val < n) : Trial.region e (F α) (o.step α).hub := by
  have p := (h.done.scoped (Reform.nested z.ordered e) (Reform.support a) g).1
  rw [(h.done.row _ g).zone,Reform.zone_at] at p
  exact p

theorem support (g : Regular t F) (e : V ≃ Fin m) (α : Fin k) :
    insideRow e F α (Stream.base e (F α)) := fun _ d => (g.good _).localRow _ d

theorem remain (g : Regular t F) (p : β < α) (x : insideRow e F α f) :
    insideRow e F α ((Stream.linear e (F β))ᵀ *ᵥ f) := by
  intro j v
  rw [Stream.linear,Adapt.Stage.fan_eq,fork_back,Pi.add_apply,x j v,zero_add]
  by_cases d : Trial.region e (F α) (e (F β).origin)
  · have y : ¬Trial.region e (F β) j := by
      intro u
      apply v
      rw [Trial.region,e.symm_apply_apply] at d
      exact (g.nested _ _ p _ _ (g.good _).origin u).mp d
    rw [Pi.smul_apply,Pi.sub_apply,support g e β j y,Star.delta,
      if_neg (by rintro rfl; contradiction),sub_self,smul_zero]
  rw [x _ d,zero_smul,Pi.zero_apply]

theorem History.cancel (h : History z e D W o n)
    (v : β.val < n) (b : idle t e D F β) (f : Fin m → K) (c : K) :
    (o.step β).act (c • ((Stream.linear e (F β))ᵀ *ᵥ f)) = c • f := by
  have w := (z.step β).good
  rw [← (h.done.valid _ v).applies,h.hub _ v b,h.row _ v b,mulVec_transpose,
    smul_vecMul,vecMul_vecMul,← Stream.linear,mul_nonsing_inv _ (linear_unit e w),vecMul_one]

theorem History.skip (h : History z e D W o n) (a : Trial.Answers e F X D W)
    (g : Regular t F) (v : β.val < n) (u : β < α) (p : idle t e D F α)
    (b : ¬idle t e D F β) (w : insideRow e F α f) (c : K) :
    (o.step β).act (c • f) = c • f := by
  have d : live t e D F β := ⟨g.lower u p.1,by_contra (fun q => b ⟨g.lower u p.1,q⟩)⟩
  have x := w _ (Finset.disjoint_left.mp (g.separate u d p) (h.inside a v))
  rw [Adapt.Stage.act,Pi.smul_apply,x,smul_zero,zero_smul,sub_zero]

end
end FastLDMI.Tier.Forced
