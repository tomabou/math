import FastLDMI.Tier.Restrict

/-! # Realized branches after all expired roots have been opened -/


open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Tier
open Polar Bundle Arbor Motion
noncomputable section

variable {V U K : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
  {P : Book V K} {Y : Bin V K} {C D : V → Prop} {h i j : V}
  {M A N : Polar.Change V K} {e : U → V} {k : U} {q : V → ℤ}
  {x y : Store V K} {u θ : ℤ} {d : Decision V K} {f : V → K}

namespace Pending
variable (p : Pending P Y x M θ)
include p

theorem released (i : V) :
    Front P Y (fun j => scatter x j = scatter x i) (scatter x i) x.q (recovered x M)
      (recover x (scatter x i)) θ := by
  cases a : below x i with
  | none =>
    have e : (fun j => scatter x j = scatter x i) = (fun j => x.m j = x.m i) := by
      ext j
      by_cases t : x.m j = x.m i
      · simp [scatter,below_eq t,t,a]
      exact iff_of_false (p.apart t) t
    rw [e,recover,below_eq (p.same i),a]
    have v : scatter x i = x.m i := by simp [scatter,a]
    rw [v]
    exact ⟨(p.closed a).1.congr rfl (p.agree a),(p.closed a).2⟩
  | some w =>
    obtain ⟨y,f⟩ := w
    obtain ⟨A,b,n,_,q,v,c⟩ := p.opened a
    have k := p.recover_agrees a n v q
    rw [p.released_region a,recover,below_eq (p.same i),a,scatter_on a rfl]
    exact ⟨(b.stored _ rfl).congr rfl
      ⟨fun j s => k.1 j s.1,fun j t u z => k.2 _ _ u.1 z.1⟩,c i rfl⟩


theorem block_out : Local (scatter x) (recovered x M) := by
  intro i j n
  have t : x.m (slot j) = x.m (slot i) := (p.local_undo n).symm
  change scatter x (slot i) = scatter x (slot j)
  cases a : below x (slot i) with
  | none => simp [scatter,below_eq t,t,a]
  | some w =>
    obtain ⟨y,f⟩ := w
    obtain ⟨A,b,r,_,q,v,_⟩ := p.opened a
    rw [scatter_on a rfl,scatter_on a t]
    rw [(p.recover_agrees a r v q).2 _ _ rfl t] at n
    exact b.block _ _ rfl t n

theorem price_out : Respects (-x.q) x.q (reload x) := by
  intro i j n
  rw [reload,of_apply] at n
  split at n
  · rename_i t
    cases a : below x i with
    | none => simp [a] at n
    | some w =>
      obtain ⟨y,f⟩ := w
      obtain ⟨M,b,_,_,q,_⟩ := p.opened a
      simp only [a,decoded] at n
      split at n
      · contradiction
      rw [Pi.neg_apply,q i rfl,q j t.symm]
      exact b.price _ _ rfl t.symm n
  exact (p.allowed.transpose.mul p.price).mul p.allowed n



theorem border_out (i j : V) (v : reload x i j ≠ 0) : scatter x i ≠ scatter x j := by
  by_cases a : x.m i = x.m j
  · rw [reload,of_apply,if_pos a] at v
    cases t : below x i with
    | none => simp [t] at v
    | some z =>
      obtain ⟨y,f⟩ := z
      rw [scatter_on t rfl,scatter_on t a.symm]
      intro e
      simp [t,decoded,e] at v
  exact p.apart a

theorem inner (a : below x i = some (y,f)) (b : x.m j = x.m i) :
    reload x i j = y.B i j := by
  obtain ⟨_,u,_⟩ := p.opened a
  simp only [reload,of_apply,if_pos b.symm,a,decoded]
  split
  · exact Eq.symm (by by_contra n; exact u.border _ _ rfl b n (by assumption))
  rfl

theorem alt_out : Alt (reload x) := by
  refine ⟨fun i => by by_contra n; exact p.border_out i i n rfl,fun i j => ?_⟩
  by_cases a : x.m j = x.m i
  · cases t : below x i with
    | none => simp [reload,below_eq a,t,a]
    | some z =>
      obtain ⟨y,f⟩ := z
      obtain ⟨_,u,_⟩ := p.opened t
      rw [p.inner t a,p.inner ((below_eq a).trans t) a.symm]
      exact u.skew _ _ rfl a
  simpa only [reload,of_apply,if_neg a,if_neg (Ne.symm a)] using
    ((undo x).skew p.alt).skew i j

theorem finish : Cache P Y All (release x) (recovered x M) ∧ Clear Y All (release x) θ := by
  have h (i) : Front P Y (region All (scatter x) (scatter x i)) (scatter x i)
      x.q (recovered x M) (recover x (scatter x i)) θ := by
    have e : region All (scatter x) (scatter x i) =
        (fun j => scatter x j = scatter x i) := by ext; simp [region,All]
    rw [e]; exact p.released i
  exact ⟨⟨⟨fun i _ => p.fixed_out i,fun i _ => (h i).1.face,fun _ _ _ _ n => p.block_out n,
    fun _ _ _ _ n => p.price_out n,fun _ _ _ _ => p.alt_out.skew _ _,fun _ _ => p.alt_out.diag _,
    fun _ _ _ _ => p.border_out _ _⟩,fun i _ => (h i).1⟩,fun i _ => (h i).2⟩

end Pending

end
end FastLDMI.Tier
